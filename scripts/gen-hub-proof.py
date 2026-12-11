#!/usr/bin/env python3
"""Replay the strict JSON round-trip theorem against the published module.

Bend qualifies constructors by module, so a local proof over Json.Val cannot
prove a consumer's law over the hub Json.Val. Copy the constructor-dependent
proof terms and share the rest. The generated terms are ordinary checked Bend.
"""

import argparse
import os
from collections import deque
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent.parent
JSON = ROOT / 'json'
RUNTIME = JSON / 'json.bend'
START = JSON / 'bridge-proof.bend'
HUB = JSON / 'hub'
ENTRY = JSON / 'hub-proof.bend'
# Keep the consumer's published pin until its re-pin wave; VERSION may be unpublished.
RELEASE = 'bend-kit-json@0.7.3.3/json.bend'
ITEM = re.compile(r'^(type|def|law) ([\w.]+)\b', re.M)
IMPORT = re.compile(r'^import (\S+) as (\w+)', re.M)
TOKEN = re.compile(r'"(?:\\.|[^"\\])*"|#[^\n]*|(?<![\w.])([A-Za-z][\w.]*)')

sources = {}
imports = {}
items = {}
names = {}


def load(path):
    if path in sources:
        return
    text = path.read_text()
    sources[path] = text
    imports[path] = {}
    names[path] = {}
    for target, alias in IMPORT.findall(text):
        source = (path.parent / target).resolve() if target.startswith('.') else target
        imports[path][alias] = source
        if isinstance(source, Path) and source.parent == JSON and source != RUNTIME:
            load(source)
    starts = list(ITEM.finditer(text))
    for i, match in enumerate(starts):
        kind, name = match.groups()
        end = starts[i + 1].start() if i + 1 < len(starts) else len(text)
        body = text[match.start():end].rstrip()
        # Comments between declarations belong to the next declaration.
        body = re.sub(r'\n(?:\s*\n)*#[^\n]*(?:\n#[^\n]*)*\Z', '', body)
        items[path, name] = body.rstrip()
        names[path][name] = (path, name)
        if kind == 'type':
            for ctor in re.findall(r'^  ([A-Z]\w*)\{', body, re.M):
                names[path][ctor] = (path, name)


def resolve(path, name):
    alias, dot, item = name.partition('.')
    if dot and alias in imports[path]:
        source = imports[path][alias]
        return names.get(source, {}).get(item, (source, item))
    return names[path].get(name)


def sources_for_theorem():
    load(START)
    edges = {x: {ref for name in TOKEN.findall(body) if (ref := resolve(x[0], name))}
             for x, body in items.items()}
    active = set()
    queue = deque([(START, 'strict')])
    while queue:
        item = queue.popleft()
        if item in active or item not in edges:
            continue
        active.add(item)
        queue.extend(edges[item])

    # Never import the local law set indirectly into the hub proof.
    law_users = {JSON / 'LAWS.bend'}
    while more := {p for p, deps in imports.items() if law_users.intersection(deps.values())} - law_users:
        law_users.update(more)
    replay = {x for x in active if x[0] in law_users or any(y[0] == RUNTIME for y in edges[x])}
    while more := {x for x in active if replay.intersection(edges[x])} - replay:
        replay.update(more)
    return replay


def output(path):
    if path == START:
        return ENTRY
    return HUB / ('validity.bend' if path.name == 'LAWS.bend' else path.name)


def render(path, declarations, replay):
    dest = output(path)
    aliases = {}

    def qualify(source, preferred, name):
        if source not in aliases:
            used = {alias for alias, _ in aliases.values()}
            alias, i = preferred, 1
            while alias in used:
                i += 1
                alias = f'{preferred}{i}'
            target = os.path.relpath(source, dest.parent) if isinstance(source, Path) else source
            if isinstance(source, Path) and not target.startswith('.'):
                target = './' + target
            aliases[source] = alias, target
        return aliases[source][0] + '.' + name

    def replace(match):
        token = match[1]
        if token is None:
            return match[0]
        item = resolve(path, token)
        if item is None:
            return token
        source, _ = item
        if item in replay and source == path:
            return token
        first, dot, rest = token.partition('.')
        alias, name = (first, rest) if dot and first in imports[path] else ('Shared', token)
        target = RELEASE if source == RUNTIME else output(source) if item in replay else source
        return qualify(target, alias, name)

    def rewrite(body):
        lines = []
        for line in body.splitlines():
            if line.lstrip().startswith('#'):
                lines.append(line)
                continue
            declaration = ITEM.match(line)
            prefix = declaration.end() if declaration else 0
            lines.append(line[:prefix] + TOKEN.sub(replace, line[prefix:]))
        return '\n'.join(lines)

    body = '\n\n'.join(rewrite(items[item]) for item in declarations)
    deps = ''.join(f'import {target} as {alias}\n' for alias, target in aliases.values())
    return f'# Generated from json/{path.name} by python3 scripts/gen-hub-proof.py.\nimport Base\n{deps}\n{body}\n'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    replay = sources_for_theorem()
    result = {output(path): render(path, declarations, replay)
              for path in sources
              if (declarations := [item for item in items if item[0] == path and item in replay])}
    if args.check:
        stale = [path for path, text in result.items() if not path.is_file() or path.read_text() != text]
        stale.extend(sorted(set(HUB.glob('*.bend')) - result.keys()))
        if stale:
            for path in stale:
                print(f'{path.relative_to(ROOT)}: regenerate with python3 scripts/gen-hub-proof.py')
            raise SystemExit(1)
    else:
        HUB.mkdir(exist_ok=True)
        for path in set(HUB.glob('*.bend')) - result.keys():
            if path.read_text().startswith('# Generated from json/'):
                path.unlink()
        for path, text in result.items():
            path.write_text(text)


if __name__ == '__main__':
    main()
