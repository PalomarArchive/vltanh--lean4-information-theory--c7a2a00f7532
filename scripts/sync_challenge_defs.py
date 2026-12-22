#!/usr/bin/env python3
"""Copy the definitions of each Palomar entry into its Challenge, or check the copies.

Comparator requires every constant that a Challenge statement uses to be the same in the Challenge
and in the Solution's environment. A Challenge may import only Mathlib, and the Solution may not
import the Challenge, so the definitions of an entry are in the module `palomar/<Entry>/Defs.lean`,
which the Solution imports, between

    -- BEGIN SHARED DEFINITIONS: <name>
    -- END SHARED DEFINITIONS: <name>

and this script copies the marked blocks verbatim into `palomar/<Entry>/Challenge.lean`. The two
files must also have the same blocks and import the same modules in the same order, so that the
definitions elaborate in the same way in both, which the script checks.

Run from anywhere in the repository:

    python3 scripts/sync_challenge_defs.py           # rewrite the blocks in the Challenges
    python3 scripts/sync_challenge_defs.py --check   # exit 1 if a copy differs (for CI)
"""

import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
BEGIN = '-- BEGIN SHARED DEFINITIONS: {}\n'
END = '-- END SHARED DEFINITIONS: {}\n'


def blocks(text: str) -> list[str]:
    """The names of the marked blocks of a file, in order."""
    return re.findall(r'^-- BEGIN SHARED DEFINITIONS: (.*)$', text, re.M)


def span(text: str, name: str, block: str) -> tuple[int, int]:
    """The span of a block in `text`, markers included."""
    begin, end = BEGIN.format(block), END.format(block)
    i, j = text.find(begin), text.find(end)
    if i < 0 or j < i or text.count(begin) != 1 or text.count(end) != 1:
        sys.exit(f'{name}: expected exactly one pair of markers for the block "{block}"')
    return i, j + len(end)


def imports(text: str) -> list[str]:
    """The import lines of a file."""
    return re.findall(r'^(?:public )?(?:meta )?import .*$', text, re.M)


def sync(entry: Path, check: bool) -> bool:
    """Copy (or, with `check`, compare) the blocks of one entry; return whether it was current."""
    path, defs_path = entry / 'Challenge.lean', entry / 'Defs.lean'
    name, defs_name = (str(p.relative_to(ROOT)) for p in (path, defs_path))
    chal, defs, current = path.read_text(), defs_path.read_text(), True
    if not blocks(defs) or blocks(chal) != blocks(defs):
        sys.exit(f'{name}: expected the blocks {blocks(defs)}, found {blocks(chal)}')
    if imports(chal) != imports(defs):
        print(f'{name}: the imports differ from those of {defs_name}')
        current = False
    for block in blocks(defs):
        di, dj = span(defs, defs_name, block)
        ci, cj = span(chal, name, block)
        if chal[ci:cj] != defs[di:dj]:
            current = False
            if check:
                print(f'{name}: the block "{block}" differs from {defs_name}; '
                      'run python3 scripts/sync_challenge_defs.py')
            chal = chal[:ci] + defs[di:dj] + chal[cj:]
    if not check:
        path.write_text(chal)
        print(f'{name}: {", ".join(blocks(defs))} copied from {defs_name}')
    elif current:
        print(f'{name}: the blocks {", ".join(blocks(defs))} and the imports match {defs_name}')
    return current


def main() -> None:
    args = sys.argv[1:]
    if any(a != '--check' for a in args):
        print(__doc__.strip())
        sys.exit(0 if args[0] in ('-h', '--help') else 2)
    check = '--check' in args
    entries = sorted(p.parent for p in (ROOT / 'palomar').glob('*/Challenge.lean'))
    current = [sync(entry, check) for entry in entries]
    if check and not all(current):
        sys.exit(1)


if __name__ == '__main__':
    main()
