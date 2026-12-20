# Checking the Lean proof

The [proof index and hypothesis list](../README.md#formal-verification) accompany [the theorem](Pipeflow/Main.lean). Its conclusion is defined in [Statement.lean](Pipeflow/Statement.lean). The theorem takes 22 analytic hypotheses formulated from the cited results and six mathematical consequences of seven computer-assisted tests. The passages from those sources and tests to the hypotheses are external to Lean. The [certificate checks](../REPLAY.md) are separate.

## Build

Use the `lean/` directory for all commands below. The project pins Lean 4.32.0 and [Mathlib v4.32.0](https://github.com/leanprover-community/mathlib4/tree/81a5d257c8e410db227a6665ed08f64fea08e997). Lake resolves the nine packages from [the manifest](lake-manifest.json). On a first installation allow Lake to fetch them. The optional command `lake exe cache get` downloads precompiled dependencies.

```sh
export LEAN_NUM_THREADS=1
lake build
```

The verification used a clean copy with no local build products and links to the nine already built dependencies. All nine Git revisions matched the manifest. The default build compiled all 232 local modules in the import closure of `Pipeflow.Main` (3,572 Lake jobs including dependencies). Lean issued 32 warnings about unused variables or simplification arguments, tactic style, redundant tactics and deprecated names.

The SHA-256 of the sorted source checksums was `0d515fad850d24fb65991cbae28ee81bf959d89802f052b1db45935b54e3c820`. The digest includes paths, the 232 modules, `Axioms.lean`, the Lake configuration, manifest and toolchain. It excludes documentation and `.lake/`. Recompute it with GNU tools.

```sh
find . -path ./.lake -prune -o -type f \( -name '*.lean' -o -name 'lakefile.*' -o -name 'lake-manifest.json' -o -name 'lean-toolchain' \) -print0 | LC_ALL=C sort -z | xargs -0 sha256sum | sha256sum
```

## Axioms

```sh
lake env lean Axioms.lean
```

All eleven reports follow. These are foundational dependencies of the implications proved in Lean. The reports do not discharge the theorem's arguments.

```text
'Pipeflow.sectorExistence' depends on axioms: [propext, Classical.choice, Quot.sound]
'Pipeflow.modalGraphsAll' depends on axioms: [propext, Classical.choice, Quot.sound]
'Pipeflow.regularCartesian' depends on axioms: [propext, Classical.choice, Quot.sound]
'Pipeflow.EnergyMargin.determinant' depends on axioms: [propext, Classical.choice, Quot.sound]
'Pipeflow.energyMargin' depends on axioms: [propext, Classical.choice, Quot.sound]
'Pipeflow.firstNeutral' depends on axioms: [propext, Classical.choice, Quot.sound]
'Pipeflow.excludeNeutral' depends on axioms: [propext, Classical.choice, Quot.sound]
'Pipeflow.uniformSpectralEdge' depends on axioms: [propext, Classical.choice, Quot.sound]
'Pipeflow.uniformResolvent' depends on axioms: [propext, Classical.choice, Quot.sound]
'Pipeflow.decayUniform' depends on axioms: [propext, Classical.choice, Quot.sound]
'Pipeflow.linearStability' depends on axioms: [propext, Classical.choice, Quot.sound]
```

In a separate control with the same hypotheses and conclusion, replacing the proof with `sorry` produced a warning and added `sorryAx` to the report. A second control tried to use `Pipeflow.linearStability` directly as a proof of `Pipeflow.LinearStability` without any of its arguments. Lean rejected it with a type mismatch and returned status 1. A separate `#check` resolved all 35 declarations in the proof index. The six other names there are local hypotheses. The control and index files are outside the repository.

## Kernel replay

```sh
lake env leanchecker --fresh -v Pipeflow.Main
```

Lean 4.32.0's `leanchecker` printed `replaying Pipeflow.Main with --fresh` and exited successfully. In this mode it replays the constants of the module and its imports in an empty Lean environment, including the final theorem. The toolchain's replay procedure skips unsafe and partial declarations. This uses the Lean kernel itself. The export tools `leanexport` and `leanchecker-paranoid` were unavailable for this toolchain. No independent kernel check is claimed.
