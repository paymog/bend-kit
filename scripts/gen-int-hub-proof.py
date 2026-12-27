#!/usr/bin/env python3
"""Write int/hub: the two-half refinement proofs over the published types.

Bend qualifies types by module, so a package that imports int from the hub
cannot use a proof over ./int.bend. Each file here is a copy that imports the
published int as New. Files that name no int type are shared, not copied.
"""
from pathlib import Path
import re
import sys

INT = Path(__file__).resolve().parent.parent / 'int'
# Keep the consumers' published pin until their re-pin wave; VERSION may be unpublished.
RELEASE = 'bend-kit-int@0.3.0.0/int.bend'
FILES = [f'{name}-proof.bend' for name in ('append', 'halves', 'halves-shift', 'halves-div', 'halves-mul', 'halves-ops', 'halves-text')]


def target(match):
    path, alias = match.groups()
    if path == './int.bend' and alias == 'New':
        return f'import {RELEASE} as New'
    if path.startswith('./') and path[2:] in FILES:
        return match[0]
    return f"import {'.' + path if path.startswith('./') else '../' + path} as {alias}"


# While VERSION is ahead of the hub, the copies keep the proofs of the published source.
if '--check' in sys.argv and (INT / 'VERSION').read_text().strip() not in RELEASE:
    sys.exit()

stale = False
for name in FILES:
    text = re.sub(r'^import (\.\S+) as (\w+)', target, (INT / name).read_text(), flags=re.M)
    text = f'# Generated from int/{name} by python3 scripts/gen-int-hub-proof.py.\n{text}'
    dest = INT / 'hub' / name
    if '--check' not in sys.argv:
        dest.parent.mkdir(exist_ok=True)
        dest.write_text(text)
    elif not dest.is_file() or dest.read_text() != text:
        print(f'int/hub/{name}: regenerate with python3 scripts/gen-int-hub-proof.py')
        stale = True
sys.exit(stale)
