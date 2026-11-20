# Width-nine certificate replay

- `ladder-9-upper.json` records the resolution series for each of the 585 width-nine targets. `w9-index.json` fixes the order of the 244 integral contraction blocks.
- `generate.py` reconstructs the Hom bases, contraction blocks, and profiles. It writes 80 Lean modules and a manifest. It uses only Python 3.10 or later and its standard library.
- The generated sources share 96 profiles across 342,225 target and evaluation pairs. The 74 target batches keep changes to one batch from rebuilding the others.
- Lean checks the finite certificate data with `decide +kernel`. It uses the contraction identities over the integers to prove exactness over each field.

## Does replay reproduce the checked-in Lean sources?

- Run this from the Lean repository root. The generator writes only to the new output directory.

```bash
set -e
P=P2506_01828/LadderCertificate/WidthNine
out=$(mktemp -d "${TMPDIR:-/tmp}/width-nine.XXXXXXXX")
python3 -B "$P/generator/generate.py" "$out"
for f in "$out"/*.lean; do
  cmp "$f" "$P/${f##*/}"
done
test "$(find "$out" -maxdepth 1 -name '*.lean' | wc -l | tr -d ' ')" = 80
```

- The comparison checks reproducibility, not proof validity. Compile `P2506_01828.LadderCertificate.WidthNine.SweepUpperEndpoint` and check its axioms to verify the upper bound.
