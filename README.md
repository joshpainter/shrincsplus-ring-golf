# shrincsplus-ring-golf: a Lean 4 certification of the layered-ring coverage bound

This repository, [bramcohen/shrincsplus-ring-golf](https://github.com/bramcohen/shrincsplus-ring-golf),
holds a Lean 4 formal certification of the coverage bound for the
layered-ring few-time signature (the bottom layer of a SPHINCS-style stateless hash-based
signature). It builds on the public [shrincs.golf](https://github.com/Layr-Labs/shrincs.golf)
competition package: it imports that package's statements, vendored in `src/ShrincsGolf*`, and,
like it, depends on [VCVio](https://github.com/Verified-zkEVM/VCVio),
[riscv-zkvm](https://github.com/Verified-zkEVM/riscv-zkvm) and Mathlib.

**Start at [docs/CHECKLIST.md](docs/CHECKLIST.md).** It is the root document and the single status
view: an overview of the project, the current focus, the checklist of open items, and a table of the
other documents and what each is for. [docs/CHAIN_PLAN.md](docs/CHAIN_PLAN.md) is the μG price sheet,
not a status document. Records of earlier targets and routes are in [docs/archive/](docs/archive/README.md).
The Lean library and its modules keep the name `Uniform2754` from an earlier 2,754-byte target.

Some derivations import generated tables omitted from the source tree.
[tables/README.md](tables/README.md) lists the exclusions and how to regenerate the rim proofs.

## Layout

| Path | Contents |
|---|---|
| `src/` | 17,102 `.lean` files, 74.8 MiB at `0b19a73b`, including the vendored sources and the aggregate root `Uniform2754Roots.lean`. The 1,922 generated table modules listed in `tables/EXCLUDED.csv` (494.8 MiB) are not included (see `tables/`). Module names equal file names (`src/<Module>.lean`, dotted names as `src/A/B/C.lean`). |
| `src/ShrincsGolf.lean`, `src/ShrincsGolf/` | The 7 upstream shrincs.golf modules the proofs import (`ShrincsGolf`, `.Statements`, `.Security`, `.Programs`, `.Riscv`, `.Oracle`, `.Parameters`), vendored unchanged from commit `1803805f94703c83f68110b5fda3eb326ce41557` (Apache-2.0, see the `LICENSE` and `THIRD_PARTY_NOTICES.md` next to them). |
| `src/ShrincsGolfCandidate/Bgs4/` | 17 modules copied unchanged from the bundled `submission/` (not found, to be traced) of shrincs.golf at the pinned commit (Apache-2.0, see the `LICENSE` and `THIRD_PARTY_NOTICES.md` next to them). They are not importable from the upstream Lake package, so they are compiled here. |
| `tables/` | [README.md](tables/README.md) and `EXCLUDED.csv`: the 1,922 generated table modules that are not included, with their sizes and the generator each one names. |
| `tools/build.py` | Module-by-module checker with a content-hash cache in `.build/`. |
| `generators/` | Python/C++ scripts that wrote the generated tables, and `generators/recovered/` (sources recovered from the original scratch directories, with their own report and manifest). |
| `data/` | Small inputs of the generators. Large inputs are listed in [data/README.md](data/README.md) with how to regenerate them. |
| `docs/` | Plan, state and design notes. |

## What builds now

Run `python3 tools/buildable.py --roots` to see the status of each of the 55 imports
of [Uniform2754Roots](src/Uniform2754Roots.lean). At `8d8dc10b`:

- **16 roots have complete local imports.** The tool calls these `buildable`.
  It does not check external packages or run Lean. The inventory rejects local import
  cycles, even in modules blocked by omitted tables.
- **30 roots are present but depend on excluded tables.**
- **9 roots are themselves excluded tables.**

A present root with missing local imports but no excluded tables counts under
`roots_missing_only` in `--json`. A root with both problems counts once under
`roots_table_blocked`; `--roots` lists both problems.

The [CI smoke check](.github/workflows/ci.yml) selects nine of those 16 roots,
plus changed modules with complete local imports on pull requests. A passing
[smoke run](https://github.com/bramcohen/shrincsplus-ring-golf/actions/runs/51666306031)
does not mean all 16 roots have been checked.

To run the same Python regression tests as the CI hygiene job, use
`python3 -B -m unittest discover -s tools -v` from the repository root. These tests
use the standard library and do not require Lean or regenerated tables.

`python3 tools/check_imports.py` scans every `src/` header, including files outside the
root closures. It recognizes the package roots in `tools/build.py` without checking installed
packages. The build, inventory and scheduling tools share a header reader. It skips
nested block comments and line comments between import tokens, and recognizes
primes and quoted simple name components such as `Sub.«Node»`.
The inventory lists unresolved names and their direct importers, then reports exclusions with
no direct importer (informational only). CI adds `--check-exclusions` to reject excluded
names already in `src/`. Omit that flag when testing locally regenerated tables.
The unresolved names must match
[`tools/missing_imports.txt`](tools/missing_imports.txt) exactly. Delete a name when its
source is restored, its table is listed, or its last import is removed. CI also compares
against the base revision with `--base-allowlist` so the set can only shrink.

`python3 tools/build.py --missing-tables` lists every table import, with its importers.
Selecting an excluded table as a target does not count as an import.
`--check-imports` reports these imports as excluded-table references, separately from unresolved
imports. Checking a module whose closure reaches a table stops with the list of tables it needs.

## Building

The checkout, Python setup and cache actions in CI run on Node.js 24. Local builds do not need Node.js.

You need [elan](https://github.com/leanprover/elan); `lean-toolchain` selects
`leanprover/lean4:v4.33.1`. `lakefile.toml` requires the same packages, at the same commits, as
Layr-Labs/shrincs.golf `1803805f94703c83f68110b5fda3eb326ce41557`: VCVio
`25f26bfee60d6700644eb1a69f091091948f15da`, riscv-zkvm `4634e41b229da4256e4a1f1688b94133fffa4af0`
and Mathlib `v4.33.1` (`0df444a360eaa60ab8c11dca51a86af692955474`). `lake-manifest.json` pins
every transitive package exactly as shrincs.golf's manifest at that commit does.

shrincs.golf itself is not a Lake dependency. Its `ShrincsGolfCandidate` library claims every
`ShrincsGolfCandidate.*` module name, so Lake would find two providers for the 17
`ShrincsGolfCandidate.Bgs4.*` modules in `src/`, and upstream does not ship them as Lake modules.
The seven upstream modules the proofs need are vendored instead, as a separate `ShrincsGolf`
library built with upstream's `autoImplicit = false`.

The `globs` of the `Uniform2754` library list the modules present in `src/`. Build a root that
builds now, for example:

```sh
lake exe cache get                                  # Mathlib build cache
lake build Uniform2754HighSourceOrderedSuper        # plain Lake route
```

or, module by module with a resumable cache:

```sh
lake exe cache get
lake build $(python3 tools/build.py --external-targets)   # the VCVio/RiscvZkvm modules imported
lake env python3 tools/build.py Uniform2754HighSourceOrderedSuper
```

Building `Uniform2754Roots` requires the missing roots and their dependencies.

`tools/build.py` compiles each module with `lean -R src -o .build/<Module>.olean` in dependency
order and skips modules whose source and imports are unchanged. Before creating or
reusing the cache, it checks the exact Lean release reported by `lean --version`,
including when Python runs with `-O`. Pass any module name to check just its closure.
`--help` lists the options without building. Unknown or abbreviated options
exit with status 2 before compilation. `--plan` prints the module count, and `--check-imports`
only verifies that every import resolves. `UNIFORM_LEAN_THREADS` sets `lean -j` (default 4).

Lean searches `.build/` before the external dependencies. If a local source is removed,
its cached `.olean` can mask a missing import or override a replacement on `LEAN_PATH`.
Both the build and `--check-imports` stop and name the conflicting file in that case.
Restore the source if it is still local, or move `.build/` aside and rebuild. The checker
does not delete the cache or its timing records.

To measure the local Lean sources for one or more roots without compiling, run:

```sh
python3 tools/build.py --source-size Uniform2754ChainCount Uniform2754ChainSlot
```

The report counts each reachable `.lean` file (including vendored sources) and directory
below `src/` once. It excludes external packages and non-Lean files. Exit status is 0 within
the limits (1,000 entries, 8 MiB per file, 32 MiB total), 1 over a limit, or 2 if the
inventory is incomplete, the local imports form a cycle, or the options conflict.
Cycles are printed in import order instead of reporting a size. Missing tables and unknown imports make
the counts lower bounds, even when already over a limit. This does not check package
availability, proof correctness, or the layout of a final submission.

## Proof conventions

- No `sorry`, no `axiom` declarations and no `native_decide`. Every theorem should depend on at
  most `propext`, `Classical.choice` and `Quot.sound` (check with `#print axioms`).
- Large finite checks use `decide +kernel` and `eval%` to inline computed values. Many modules
  raise `maxHeartbeats`/`maxRecDepth` locally.
- No module reads a file during elaboration. Tables are Lean modules, and each one gives its
  provenance in its module header.
- `Alias29RvTactic` contains the only `unsafe`/`@[implemented_by]` code, in a tactic's evaluation
  helpers.
- Modules are checked with Lean's default options (no `leanOptions` for the `Uniform2754`
  library in `lakefile.toml`); only the vendored `ShrincsGolf` modules use upstream's
  `autoImplicit = false`.

### Checking axioms for a module

[The axiom auditor](tools/check_axioms.lean) checks every declaration in each named
module, including auxiliary definitions. It reads compiled files, not sources, so build
first. This example needs only the pinned Lean toolchain and Python:

```sh
python3 tools/build.py Uniform2754ChainStorePack &&
  lean --run tools/check_axioms.lean --json .build/axioms.jsonl Uniform2754ChainStorePack
```

The auditor searches `.build/` automatically. For modules that also need external
packages, use the [build instructions](#building) above and run the auditor with
`lake env lean --run`. It follows each declaration's dependencies but does not audit
unrelated declarations in imported modules. Name additional modules on the same
command line to check those too.

Omit `--json .build/axioms.jsonl` for text only. Exit status 0 means no flagged
declarations, 2 means at least one depends on an axiom outside the three above,
and 1 means a usage, loading or audit error.

## Licence

MIT, see [LICENSE](LICENSE). The 17 modules under `src/ShrincsGolfCandidate/` and the 7 under
`src/ShrincsGolf.lean` and `src/ShrincsGolf/` come from shrincs.golf and keep its Apache-2.0 licence.

## Acknowledgements

Thanks to [suredesigntshirts](https://github.com/suredesigntshirts), who made available a repository attempting this certification, which we studied while planning this one.

### Contributors

The ordered-cell chain was written by [amine](https://github.com/AmineKhaldi): the 38 modules
`Uniform2754HighSourceOrderedAssembly`, `Uniform2754HighSourceOrderedBucket`, `Uniform2754HighSourceOrderedChain`, `Uniform2754HighSourceOrderedCoarse`, `Uniform2754HighSourceOrderedCollapse`, `Uniform2754HighSourceOrderedCone`, `Uniform2754HighSourceOrderedCover`, `Uniform2754HighSourceOrderedCoverReserve`, `Uniform2754HighSourceOrderedEventAssembly`, `Uniform2754HighSourceOrderedEventBBounds`, `Uniform2754HighSourceOrderedEventBCorollaries`, `Uniform2754HighSourceOrderedEventBGeneric`, `Uniform2754HighSourceOrderedEventBRows`, `Uniform2754HighSourceOrderedEventBStatus`, `Uniform2754HighSourceOrderedEventBlock`, `Uniform2754HighSourceOrderedEventBoundary`, `Uniform2754HighSourceOrderedEventBox`, `Uniform2754HighSourceOrderedEventCompanion`, `Uniform2754HighSourceOrderedEventDayCover`, `Uniform2754HighSourceOrderedEventFinal`, `Uniform2754HighSourceOrderedEventKernel`, `Uniform2754HighSourceOrderedEventPattern`, `Uniform2754HighSourceOrderedEventProcess`, `Uniform2754HighSourceOrderedEventRatio`, `Uniform2754HighSourceOrderedEventSites`, `Uniform2754HighSourceOrderedExp`, `Uniform2754HighSourceOrderedFn`, `Uniform2754HighSourceOrderedHelper`, `Uniform2754HighSourceOrderedJoint`, `Uniform2754HighSourceOrderedKernelCoarse`, `Uniform2754HighSourceOrderedLayer`, `Uniform2754HighSourceOrderedMarkov`, `Uniform2754HighSourceOrderedPin`, `Uniform2754HighSourceOrderedPinAssembly`, `Uniform2754HighSourceOrderedStep`, `Uniform2754HighSourceOrderedSuper`, `Uniform2754HighSourceOrderedTrue`, `Uniform2754HighSourceTurnExact`.
Early mirrors of these modules on `main` were committed by the maintainer; later ones carry the author's name.
