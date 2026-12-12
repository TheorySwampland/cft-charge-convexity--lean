"""Point this checkout at an existing mathlib checkout with the pinned revisions."""
import argparse
import json
from pathlib import Path
import subprocess

root = Path(__file__).resolve().parents[1]
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("mathlib", type=Path)
base = parser.parse_args().mathlib.expanduser().resolve(strict=True)
manifest = json.loads((root / "lake-manifest.json").read_text())
if (root / "lean-toolchain").read_text().strip() != (base / "lean-toolchain").read_text().strip():
    raise SystemExit("Lean versions differ")
entries = []
for p in manifest["packages"]:
    path = base if p["name"] == "mathlib" else base / ".lake/packages" / p["name"]
    rev = subprocess.check_output(["git", "-C", str(path), "rev-parse", "HEAD"], text=True).strip()
    if rev != p["rev"]:
        raise SystemExit(f'{p["name"]} is at {rev}, expected {p["rev"]}')
    subprocess.run(["git", "-C", str(path), "diff", "--quiet", "HEAD", "--"], check=True)
    spec = {key: p[key] for key in ("name", "scope", "inherited", "configFile", "manifestFile")}
    spec.update(type="path", dir=str(path))
    entries.append(spec)
    print(f'{p["name"]} {rev}')
target = root / ".lake/package-overrides.json"
payload = {"schemaVersion": "1.2.0", "packages": entries}
if target.exists():
    if json.loads(target.read_text()) != payload:
        raise SystemExit("Existing package-overrides.json has different entries. It was preserved.")
    print("Existing override matches this manifest.")
else:
    target.parent.mkdir(parents=True, exist_ok=True)
    with target.open("x") as stream:
        json.dump(payload, stream, indent=2)
        stream.write("\n")
    print("Created a local override.")
