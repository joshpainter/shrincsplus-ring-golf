#!/usr/bin/env python3
"""Check the uniform2754 import closure one module at a time.

Every module of this repository lives in src/: flat modules as src/<Module>.lean,
dotted ones as src/A/B/C.lean. That includes the seven upstream shrincs.golf modules
vendored as src/ShrincsGolf.lean and src/ShrincsGolf/*.lean. Any import that is not found
in src/ is treated as external (Mathlib, VCVio, RiscvZkvm, Lean, Std) and must already
exist as an .olean on LEAN_PATH, so run this script under `lake env`, after building the
external modules the closure imports (`--external-targets` prints them as Lake targets):

    lake exe cache get            # Mathlib build cache
    lake build $(python3 tools/build.py --external-targets)
    lake env python3 tools/build.py Uniform2754Roots

(or under `lake env` of a Layr-Labs/shrincs.golf checkout at the commit named in
lakefile.toml, which has the same dependency pins). Each module is compiled with
`lean -R src -o .build/<Module>.olean`; results are cached in .build/ by a hash of
the source and of its imports, so reruns only check what changed. The vendored
ShrincsGolf modules get `-DautoImplicit=false`, the option upstream builds them with
(and the one lakefile.toml sets for them); every other module uses Lean's defaults.

Generated tables. The large generated table modules are not in src/; tables/EXCLUDED.csv
lists them. An import of one of them is an "excluded table" reference: --check-imports
counts these separately from UNRESOLVED imports, and checking a module whose closure
reaches one stops with the list of tables it needs (regenerate them into src/ with the
scripts in generators/, or wait for the Lean definitions that replace them).
Environment: UNIFORM_LEAN_THREADS (default min(4, cpus)) sets `lean -j`.
"""
from pathlib import Path
from graphlib import CycleError, TopologicalSorter
import argparse, hashlib, json, os, re, subprocess, sys, time

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / 'src'
OUT = ROOT / '.build'


# Match dotted names as a single token. Keep quotes until after checking keywords.
_COMPONENT = r"(?:[\w'!?]+|«[\w'!?-]+»)"
_HEADER_NAME = re.compile(rf"{_COMPONENT}(?:\.{_COMPONENT})*")


def header_tokens(text):
    """Read lazily so comments can occur between any two header tokens."""
    i, n = 0, len(text)
    while i < n:
        if text.startswith('/-', i):
            depth, i = 1, i + 2
            while i < n and depth:
                if text.startswith('/-', i): depth += 1; i += 2
                elif text.startswith('-/', i): depth -= 1; i += 2
                else: i += 1
            continue
        if text.startswith('--', i):
            j = text.find('\n', i); i = n if j < 0 else j + 1; continue
        if text[i].isspace(): i += 1; continue
        match = _HEADER_NAME.match(text, i)
        if not match: return
        yield match.group()
        i = match.end()


def header_imports(text):
    """Stop at the first command; ignore examples in comments (e.g. Uniform2754HighLoadCarrierKey)."""
    out = []
    tokens = header_tokens(text)
    for token in tokens:
        if token in ('module', 'prelude'): continue
        while token in ('public', 'meta', 'private'):
            token = next(tokens, None)
        if token != 'import': break
        name = next(tokens, None)
        if name == 'all': name = next(tokens, None)
        if not name: break
        out.append(name.replace('«', '').replace('»', ''))
    return out


# Vendored upstream modules: Lake builds them in their own library (lakefile.toml) with
# the options upstream uses, so they are left out of the Uniform2754 globs.
VENDORED_ROOT = 'ShrincsGolf'
VENDORED_ARGS = ['-DautoImplicit=false']

# Non-local import roots recognized by the source inventory, buildable set and scheduler.
EXTERNAL_ROOTS = ('Init', 'Lean', 'Std', 'Mathlib', 'VCVio', 'RiscvZkvm')


def is_vendored(mod):
    return mod == VENDORED_ROOT or mod.startswith(VENDORED_ROOT + '.')


def src_path(mod):
    return SRC / (mod.replace('.', '/') + '.lean')


def lean_path_dirs():
    return [Path(p) for p in os.environ.get('LEAN_PATH', '').split(os.pathsep) if p]


def external_exists(mod, dirs):
    rel = mod.replace('.', '/') + '.olean'
    return any((d / rel).exists() for d in dirs)


def excluded_tables():
    f = ROOT / 'tables' / 'EXCLUDED.csv'
    if not f.exists(): return set()
    import csv
    with open(f, newline='') as h:
        return {r['module'] for r in csv.DictReader(h)}


def all_modules():
    return sorted('.'.join(p.relative_to(SRC).with_suffix('').parts) for p in SRC.rglob('*.lean'))


def local_order(deps, *, cycle_status=1):
    """Check for cycles before reporting or building any part of the closure."""
    try:
        return list(TopologicalSorter(deps).static_order())
    except CycleError as exc:
        # graphlib follows dependency -> importer; show the imports as written.
        print("local import cycle: " + " -> ".join(reversed(exc.args[1])), file=sys.stderr)
        sys.exit(cycle_status)


def source_size(order, absent, external):
    """Measure local Lean sources only, not an assembled submission or its dependencies."""
    max_entries, max_file, max_total = 1000, 8 * 1024**2, 32 * 1024**2
    sizes = {}
    directories = set()
    for mod in order:
        path = src_path(mod)
        rel = path.relative_to(SRC)
        sizes[rel] = path.stat().st_size
        directories.update(rel.parents)
    directories.discard(Path('.'))  # Exclude src/ itself.
    entries = len(sizes) + len(directories)
    total = sum(sizes.values())
    largest = max(sizes.values(), default=0)
    print(f'{entries}/{max_entries} entries ({len(sizes)} files, {len(directories)} directories)')
    print(f'{total}/{max_total} bytes total; {largest}/{max_file} bytes largest file')
    for path, size in sorted(sizes.items()):
        if size > max_file:
            print(f'oversized: {path} ({size} bytes)')

    # An absent local import must not silently count as an external dependency.
    unknown = {m for m in external if m.split('.')[0] not in EXTERNAL_ROOTS}
    if absent or unknown:
        print('incomplete: counts are lower bounds for the local source closure')
        for label, names in [('excluded tables', absent), ('unknown imports', unknown)]:
            if names:
                sample = ', '.join(sorted(names)[:10])
                print(f'{len(names)} {label}:', sample + (' ...' if len(names) > 10 else ''))
        return 2
    return int(entries > max_entries or total > max_total or largest > max_file)


def main(argv):
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0], allow_abbrev=False)
    parser.add_argument('targets', nargs='*', metavar='MODULE',
                        help='roots to check (default: Uniform2754Roots; all modules for '
                             '--check-imports and --missing-tables)')
    for flag, help_text in (
        ('--plan', 'print the number of modules and stop'),
        ('--source-size', 'measure local sources without Lean (exit 0 within limits, '
                          '1 over a size or entry limit, 2 incomplete or conflicting options)'),
        ('--check-imports', 'only verify imports against src/ and .olean files on LEAN_PATH'),
        ('--lake-globs', 'print the Uniform2754 library globs, excluding vendored modules'),
        ('--external-targets', 'print non-Mathlib external imports as +Module Lake targets'),
        ('--missing-tables', 'report excluded tables, their importers and transitive counts'),
    ):
        parser.add_argument(flag, dest='flags', action='append_const', const=flag, help=help_text)
    args = parser.parse_intermixed_args(argv)
    flags = set(args.flags or [])
    if '--source-size' in flags and len(flags) > 1:
        print('--source-size cannot be combined with other modes')
        sys.exit(2)
    if '--lake-globs' in flags:
        print('globs = [\n' + ''.join(f'  "{m}",\n' for m in all_modules() if not is_vendored(m)) + ']')
        return
    try:
        threads = int(os.environ.get('UNIFORM_LEAN_THREADS', min(4, os.cpu_count() or 1)))
        if threads < 1: raise ValueError
    except ValueError:
        sys.exit('UNIFORM_LEAN_THREADS must be a positive integer')
    targets = args.targets
    if not targets:
        targets = all_modules() if flags & {'--check-imports', '--missing-tables'} else ['Uniform2754Roots']
    dirs = [] if '--source-size' in flags else lean_path_dirs()
    tables = excluded_tables()
    deps, external, missing, absent, pending = {}, {}, {}, {}, list(targets)
    while pending:
        k = pending.pop()
        if k in deps: continue
        if not src_path(k).exists():
            if k in tables:  # a target that is itself an excluded table
                absent.setdefault(k, set()); deps[k] = []; continue
            if '--source-size' in flags:
                print('incomplete: missing target', k)
                sys.exit(2)
            sys.exit('Missing module ' + k)
        local = []
        for imp in header_imports(src_path(k).read_text(errors='replace')):
            if src_path(imp).exists(): local.append(imp)
            elif imp in tables: absent.setdefault(imp, set()).add(k)
            else:
                external.setdefault(imp, set()).add(k)
                if dirs and not external_exists(imp, dirs): missing.setdefault(imp, set()).add(k)
        deps[k] = sorted(set(local)); pending.extend(deps[k])
    deps = {k: v for k, v in deps.items() if src_path(k).exists()}
    order = local_order(deps, cycle_status=2 if '--source-size' in flags else 1)
    if '--source-size' in flags:
        sys.exit(source_size(order, absent, external))
    # modules whose closure reaches an excluded table
    direct = {m for by in absent.values() for m in by}
    rdeps = {}
    for k, v in deps.items():
        for x in v: rdeps.setdefault(x, set()).add(k)
    reach, stack = set(direct), list(direct)
    while stack:
        for y in rdeps.get(stack.pop(), ()):
            if y not in reach: reach.add(y); stack.append(y)
    refs = sum(map(len, absent.values()))
    if '--missing-tables' in flags:
        for imp, by in sorted(absent.items()):
            names = ': ' + ', '.join(sorted(by)[:5]) if by else ''
            print(f'excluded table {imp} imported by {len(by)} module(s){names}' + (' ...' if len(by) > 5 else ''))
        print(f'{refs} excluded-table references to {len(absent)} tables; {len(direct)} modules import one directly, '
              f'{len(reach)} reach one transitively (of {len(order)} checked)')
        return
    if '--external-targets' in flags:
        skip = ('Mathlib', 'Lean', 'Std', 'Init')
        print(' '.join('+' + m for m in sorted(external) if m.split('.')[0] not in skip))
        return
    print(len(order), 'modules,', len(external), 'external imports, with', threads, 'Lean threads per process')
    print(sum(map(is_vendored, order)), 'of them vendored from shrincs.golf (src/ShrincsGolf*)')
    if '--plan' in flags and '--check-imports' not in flags: return
    # Lean searches OUT first. A deleted local source can leave an object that
    # masks a missing dependency or shadows its replacement on LEAN_PATH.
    for imp in sorted(external):
        cached = OUT / (imp.replace('.', '/') + '.olean')
        if cached.exists():
            sys.exit(f'Local cache shadows external import {imp}: {cached}\n'
                     'Restore the local source or move .build aside and rebuild.')
    if '--check-imports' in flags:
        if not dirs: sys.exit('LEAN_PATH is empty: run under `lake env`')
        for imp, by in sorted(missing.items()):
            print('UNRESOLVED', imp, 'imported by', ', '.join(sorted(by)[:5]))
        print(f'{len(missing)} unresolved; {refs} excluded-table references to {len(absent)} tables '
              f'({len(direct)} importing modules, {len(reach)} reaching one transitively; see --missing-tables)')
        sys.exit(1 if missing else 0)
    if missing:
        sys.exit('External modules not on LEAN_PATH: ' + ', '.join(sorted(missing)))
    if absent:
        sys.exit(f'{len(absent)} generated table module(s) in this closure are not in src/ (tables/EXCLUDED.csv): '
                 + ', '.join(sorted(absent)[:10]) + (' ...' if len(absent) > 10 else '')
                 + '\nRegenerate them into src/ with generators/, or check a root whose closure has none.')
    # The checker is also copied to isolated source trees without lean-toolchain.
    release = '4.33.1'
    try:
        version = subprocess.check_output(['lean', '--version'], text=True).strip()
    except (OSError, subprocess.CalledProcessError) as exc:
        sys.exit(f'cannot run lean --version: {exc}')
    if not version.startswith(f'Lean (version {release},'):
        sys.exit(f'expected Lean {release}, got: {version}')

    OUT.mkdir(exist_ok=True)
    os.environ['LEAN_PATH'] = str(OUT) + os.pathsep + os.environ.get('LEAN_PATH', '')
    stamp = {}
    for k in order:
        dest = OUT / (k.replace('.', '/') + '.olean')
        dest.parent.mkdir(exist_ok=True, parents=True)
        tag = dest.with_suffix('.sha256')
        stamp[k] = hashlib.sha256(src_path(k).read_bytes() + ''.join(stamp[x] for x in deps[k]).encode()).hexdigest()
        if dest.exists() and tag.exists() and tag.read_text() == stamp[k]: continue
        tag.unlink(missing_ok=True)
        print('Checking', k, flush=True)
        t0 = time.time()
        extra = VENDORED_ARGS if is_vendored(k) else []
        subprocess.run(['lean', '-j', str(threads), *extra, '-R', str(SRC), '-o', str(dest), str(src_path(k))], check=True)
        with open(OUT / 'runs.jsonl', 'a') as f:
            f.write(json.dumps({'module': k, 'seconds': round(time.time() - t0, 2), 'lean_threads': threads}) + '\n')
        tag.write_text(stamp[k])


if __name__ == '__main__':
    main(sys.argv[1:])
