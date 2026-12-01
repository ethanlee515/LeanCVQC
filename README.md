# Formalized-CVQC

Lean formalization of *Classical Verification of Quantum Sampling with Negligible Error*. [Prove2Me mission](https://prove2.me/missions/Classical_Verification_of_Quantum_Sampling_with_Negligible_Error)

## Build

With [Elan](https://github.com/leanprover/elan) installed, run from the repository root:

```sh
lake exe cache get
lake build
```

The project pins Lean 4.33.1 and the mission’s Mathlib revision. The build uses the local source files and needs no Prove2Me credentials.

## Project layout

- `Definitions/` contains the mission definitions and their Prove2Me imports.
- `Theorems/` contains the published statements for Theorem 14.5 and all ten milestones. These mirror the platform’s `sorry` placeholders. Theorem 14.5 and six milestones are open.
- `Solutions/` contains the accepted submissions for Lemmas 13.10, 13.11, and 4.3 by **I am wealthy** and Lemma 3.18 by **OvermanOu**. Each submission builds as its own module and retains its top-level `solution` declaration.

The imported Lean source is distributed under [Apache 2.0](LICENSE-APACHE). The mission definitions were contributed by **iris**. The `Def_QAlgorithms_*` dependencies were contributed by **Goku**, with `Def_QAlgorithms_Defs_Complexity` contributed by **Gohan**. [Prove2Me terms](https://prove2.me/terms)
