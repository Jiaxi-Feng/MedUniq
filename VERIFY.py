"""Verify the extracted archive with Python's standard library. No files written."""
from pathlib import Path, PurePosixPath
import hashlib
import sys

def file_digest(path):
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()

def main():
    root = Path(__file__).resolve().parent
    expected = (root / "SHA256SUMS.txt").read_text(encoding="utf-8").splitlines()
    seen = set()
    failures = []
    for row in expected:
        digest, sep, relative = row.partition("  ")
        name = PurePosixPath(relative)
        if (not sep or len(digest) != 64 or not relative or "\\" in relative
                or ":" in relative or ".." in name.parts or name.is_absolute()
                or relative.casefold() in seen):
            raise ValueError("Invalid manifest entry")
        seen.add(relative.casefold())
        candidate = (root / relative).resolve()
        if root not in candidate.parents:
            raise ValueError("Entry outside archive")
        try:
            if file_digest(candidate) != digest:
                failures.append("Modified: " + relative)
        except OSError:
            failures.append("Missing or unreadable: " + relative)
    if not seen:
        raise ValueError("Empty manifest")
    if failures:
        print("\n".join(failures))
        return 1
    print(f"OK: SHA-256 matched all {len(seen)} listed files.")
    return 0

if __name__ == "__main__":
    sys.exit(main())
