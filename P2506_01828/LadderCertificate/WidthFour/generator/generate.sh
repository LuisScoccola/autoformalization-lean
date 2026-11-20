set -euo pipefail
here="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
out="${1:?Pass an output directory}"
for name in lower cell_laws width_four_tests; do
  python3 -B "$here/emit_${name}.py" "$out"
done
