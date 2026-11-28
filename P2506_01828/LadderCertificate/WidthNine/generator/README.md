# Width-nine certificate replay

- `ladder-9-upper.json` records the target resolution series. `w9-index.json` fixes the order of the integral contraction blocks.
- `generate.py` reconstructs the Hom bases, contraction blocks, and profiles. It writes Lean modules and a manifest with counts. It uses Python and its standard library.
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
for f in "$P"/SweepBatch*.lean; do
  test -f "$out/${f##*/}"
done
```

- The comparison checks reproducibility, not proof validity. Compile `P2506_01828.LadderCertificate.WidthNine.SweepUpperEndpoint` and check its axioms to verify the upper bound.
