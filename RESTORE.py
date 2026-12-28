"""Reconstruct the original ZIP, then check the entire archive with VERIFY.py."""
from pathlib import Path
import hashlib
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
ZIP = ROOT / "06_Original" / "The Logic of Logical Necessity.zip"
PARTS = ZIP.parent / "Archive-parts"


def restore():
    if ZIP.is_file():
        print("Keeping the existing ZIP and checking its contents.", flush=True)
        return

    name = ZIP.relative_to(ROOT).as_posix()
    manifest = (ROOT / "SHA256SUMS.txt").read_text(encoding="utf-8").splitlines()
    matches = [row.partition("  ")[0] for row in manifest if row.partition("  ")[2] == name]
    if len(matches) != 1 or len(matches[0]) != 64:
        raise ValueError("Expected one SHA-256 entry for the original ZIP.")

    paths = [PARTS / f"MedUniq.zip.{i:03d}" for i in range(1, 21)]
    for path in paths:
        if not path.is_file():
            raise FileNotFoundError(f"Missing archive part {path.name}")

    # Exclusive creation protects an existing file even when two copies run.
    digest = hashlib.sha256()
    stream = ZIP.open("xb")
    try:
        with stream:
            for path in paths:
                with path.open("rb") as part:
                    for block in iter(lambda: part.read(1024 * 1024), b""):
                        digest.update(block)
                        stream.write(block)
        if digest.hexdigest() != matches[0]:
            raise ValueError("The assembled ZIP failed its SHA-256 check. Check the 20 parts.")
    except BaseException:
        ZIP.unlink()
        raise
    print(f"Restored and verified {name}", flush=True)


def main():
    try:
        restore()
        return subprocess.call([sys.executable, "-B", str(ROOT / "VERIFY.py")])
    except (OSError, ValueError) as error:
        print(error, file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
