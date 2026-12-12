"""Hash the Lean sources, dependency pins, license texts and evidence from this checkout."""
import argparse
from hashlib import sha256
from pathlib import Path

root = Path(__file__).resolve().parents[1]
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--write", action="store_true", help="save a new manifest after verification")
options = parser.parse_args()
files = [*root.glob("*.lean"), *(root / "Occupation").rglob("*.lean"),
         root / "lakefile.toml", root / "lake-manifest.json",
         *(root / "interval").glob("*.lean"), *(root / "interval").glob("*.txt"),
         *(root / "interval").glob("*.md"),
         *root.glob("*.md"), root / "vendor/README.md",
         root / "lean-toolchain", *(root / "vendor").rglob("LICENSE"),
         *(root / "audit").glob("*.txt"), *(root / "script").glob("*.py")]
target = root / "audit/SHA256"
text = "".join(f"{sha256(f.read_bytes()).hexdigest()}  {f.relative_to(root)}\n" for f in sorted(files))
if options.write:
    target.write_text(text)
elif target.read_text() != text:
    raise SystemExit("Manifest mismatch. Check with shasum -a 256 -c audit/SHA256.")
print(f"{len(files)} files in the verification manifest")
