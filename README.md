# Dual-Sieve Architecture for the Hodge Conjecture

[![CI](https://github.com/BenFrohman/Hodge-Dual-Sieve/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/BenFrohman/Hodge-Dual-Sieve/actions/workflows/ci.yml)
[![Truth Gate](https://github.com/BenFrohman/Hodge-Dual-Sieve/actions/workflows/truth-gate.yml/badge.svg?branch=main)](https://github.com/BenFrohman/Hodge-Dual-Sieve/actions/workflows/truth-gate.yml)
[![Citation check](https://github.com/BenFrohman/Hodge-Dual-Sieve/actions/workflows/citation-check.yml/badge.svg?branch=main)](https://github.com/BenFrohman/Hodge-Dual-Sieve/actions/workflows/citation-check.yml)
[![Lean 4.22.0](https://img.shields.io/badge/Lean-4.22.0-blue.svg)](lean-toolchain)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25437286.svg)](https://doi.org/10.5281/zenodo.25437286)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)
[![Paper: CC BY 4.0](https://img.shields.io/badge/Paper-CC_BY_4.0-lightgrey.svg)](https://creativecommons.org/licenses/by/4.0/)

**Author:** Benjamin Stanley Frohman · ORCID [0009-0006-7068-3718](https://orcid.org/0009-0006-7068-3718) · Independent Researcher, Texas, United States

**Version:** 1.0.0 · **DOI:** [10.5281/zenodo.25437286](https://doi.org/10.5281/zenodo.25437286)

This repository contains Benjamin Stanley Frohman's **dual-sieve operational architecture** for
the verification and potential falsification of residual Hodge classes: three constructive
certificates (locality pruning, finite-order return, and coarse-graining projection) that act as
sufficient conditions for algebraicity, together with the **irreducible remainder** on which any
non-constructive obstruction or counterexample search would have to concentrate.

The Lean 4 development formalizes the **classifier logic** of this architecture on abstract
residual candidate systems: Sieve A (the constructive algebraicity-witness sieve), Sieve B (the
obstruction/falsification sieve), their soundness and compatibility, the three-way classifier with
verdicts `verified`, `falsified` and `residual`, and coarse-graining and certificate
filtrations, with finite decidable instances in which every verdict is attained. It neither proves
nor disproves the Hodge conjecture, and the geometric content of Certificates I–III is not
formalized (see [Scope](#scope)).

## Contents

| Path | Description |
| --- | --- |
| [`paper/dual_sieve_hodge.tex`](paper/dual_sieve_hodge.tex) | LaTeX preprint: *A Dual-Sieve Operational Architecture for Hodge Class Verification and Falsification*, version 1.0.0 |
| [`paper/references.bib`](paper/references.bib) | BibTeX bibliography (24 entries, wired into the paper with `\bibliography{references}`) |
| [`HodgeDualSieve.lean`](HodgeDualSieve.lean) | Library root (imports the modules below) |
| [`HodgeDualSieve/Core.lean`](HodgeDualSieve/Core.lean) | Residual candidate systems, Sieve A, Sieve B, compatibility, classifier, coarse-graining, filtrations, and the main theorems |
| [`HodgeDualSieve/Instances.lean`](HodgeDualSieve/Instances.lean) | Finite decidable instances attaining every verdict |
| [`HodgeDualSieve/Semantics.lean`](HodgeDualSieve/Semantics.lean) | Truth Gate semantics lock: `paper_claim_*`, `formal_claim_*`, `intended_correspondence_*`, `*_locked` |
| [`HodgeDualSieve/Basic.lean`](HodgeDualSieve/Basic.lean) | Reserved module for shared basic declarations |
| [`truth-gate.lock.json`](truth-gate.lock.json) | Locked statement hashes, paper sha256, toolchain and lock metadata |
| [`scripts/verify-lock.sh`](scripts/verify-lock.sh) | Truth Gate verifier |
| [`scripts/TruthGateAudit.lean`](scripts/TruthGateAudit.lean) | `#print axioms` of every locked theorem and correspondence |
| [`scripts/AxiomAudit.lean`](scripts/AxiomAudit.lean) | Whole-library axiom audit used by CI |
| [`scripts/check_no_sorry.py`](scripts/check_no_sorry.py) | Source scan for `sorry`, `admit`, `native_decide`, `sorryAx` and `axiom` declarations |
| [`scripts/citation_check.py`](scripts/citation_check.py) | Citation metadata checker (`CITATION.cff`, README citation section, bibliography and citation density) |
| [`.github/workflows/ci.yml`](.github/workflows/ci.yml) | Lean build, sorry scan, axiom audit, kernel replay (`lean4checker`), LaTeX PDF build, CI artifacts |
| [`.github/workflows/truth-gate.yml`](.github/workflows/truth-gate.yml) | Truth Gate workflow |
| [`.github/workflows/citation-check.yml`](.github/workflows/citation-check.yml) | `cffconvert --validate` and `scripts/citation_check.py --check` |
| [`lakefile.toml`](lakefile.toml), [`lake-manifest.json`](lake-manifest.json), [`lean-toolchain`](lean-toolchain) | Build configuration; Lean `v4.22.0`, Mathlib `v4.22.0` pinned by manifest |
| [`LICENSE`](LICENSE), [`NOTICE`](NOTICE), [`CONTRIBUTING.md`](CONTRIBUTING.md) | Licensing and contribution notes |
| [`AUTHORS.md`](AUTHORS.md) | Author and maintainer |
| [`CITATION.cff`](CITATION.cff) | Citation metadata (Citation File Format 1.2.0) |
| [`SECURITY.md`](SECURITY.md) | Security and vulnerability reporting policy |

## Architecture overview

The preprint organizes the approach as a four-stage pipeline:

1. **Generation.** Isolate the residual module `R^p(X)`: rational Hodge classes of type `(p,p)`
   modulo divisor intersections and known tautological classes.
2. **Certification.** Test each residual class against the constructive certificates:
   Certificate I (locality pruning), Certificate II (finite-order return), and
   Certificate III (coarse-graining projection, stated in the preprint for hyperkähler
   fourfolds of `K3^[2]`-type). Together these certificates form **Sieve A**.
3. **Archiving.** Record explicit cycle witnesses for classes that pass at least one certificate.
4. **Targeting.** Apply obstruction arguments (**Sieve B**) and restrict counterexample searches to
   the irreducible remainder `F(X)`, the residual classes accepted by neither sieve.

The three-way Dual-Sieve classifier labels every candidate `verified` (accepted by Sieve A),
`falsified` (rejected by Sieve A and obstructed by Sieve B), or `residual` (accepted by neither).

## Formalization

A `ResidualSystem C` equips a type `C` of candidate classes with predicates `algebraic`,
`witness` (Sieve A) and `obstruction` (Sieve B), together with soundness fields for both sieves.

Theorems in `HodgeDualSieve/Core.lean` (namespace `HodgeDualSieve`):

| Lean theorem | Paper | Statement |
| --- | --- | --- |
| `sieveA_soundness` | Theorem, `thm:sieveA` | If Sieve A accepts a candidate, it is algebraic |
| `sieveB_soundness` | Theorem, `thm:sieveB` | If Sieve B obstructs a candidate, it is not algebraic |
| `sieveA_sieveB_compatible` | Theorem, `thm:compat` | Sieve A and Sieve B are compatible |
| `witness_excludes_obstruction` | Theorem, `thm:excl` | A candidate accepted by Sieve A is not obstructed by Sieve B |
| `no_witness_and_obstruction` | Theorem, `thm:noncontra` | No candidate is both accepted by Sieve A and obstructed by Sieve B |
| `classify_eq_verified_iff` | Theorem, `thm:cv` | The classifier returns `verified` iff the candidate is verified |
| `classify_eq_falsified_iff` | Theorem, `thm:cf` | The classifier returns `falsified` iff the candidate is falsified |
| `classify_eq_residual_iff` | Theorem, `thm:cr` | The classifier returns `residual` iff the candidate is residual |
| `classifier_exhaustive` | Theorem, `thm:exhaustive` | Every candidate is verified, falsified, or residual |
| `classifier_partition` | Theorem, `thm:partition` | Exhaustive and exclusive three-way partition |
| `verified_algebraic` | Theorem, `thm:va` | Every verified candidate is algebraic |
| `falsified_not_algebraic` | Theorem, `thm:fna` | Every falsified candidate is non-algebraic |
| `nonalgebraic_falsified_or_residual` | Theorem, `thm:nfr` | Every non-algebraic candidate is falsified or residual |
| `nonalgebraic_unobstructed_residual` | Theorem, `thm:nur` | Every non-algebraic candidate not obstructed by Sieve B is residual |
| `algebraic_of_residual_empty` | Theorem, `thm:empty` | Empty residual class and no obstructions imply every candidate is algebraic |
| `coarseGraining_soundness` | Theorem, `thm:cgs` | The coarse-graining projection sieve is sound |
| `coarseGraining_witness_invariant` | Theorem, `thm:cgw` | Fine Sieve A witnesses are accepted by the projection sieve |
| `coarseGraining_verified_mono` | Theorem, `thm:cgvm` | Refinement by coarse-graining enlarges the verified ledger |
| `coarseGraining_residual_mono` | Theorem, `thm:cgrm` | Refinement by coarse-graining shrinks the residual class |
| `coarseGraining_falsified_mono` | Theorem, `thm:cgfm` | Refinement by coarse-graining shrinks the falsified class |
| `coarseGraining_verdict_invariant` | Theorem, `thm:cgvi` | Fine witnesses stay `verified` after refinement and are algebraic |
| `coarseGraining_refine_verified_algebraic` | Theorem, `thm:cgrv` | Candidates verified after refinement are algebraic |
| `filtration_verified_mono` | Theorem, `thm:fvm` | Verified candidates persist to later filtration stages |
| `filtration_residual_antimono` | Theorem, `thm:fram` | Residual candidates at a stage were residual at earlier stages |
| `filtration_falsified_antimono` | Theorem, `thm:ffam` | Falsified candidates at a stage were falsified at earlier stages |

Propositions in `HodgeDualSieve/Instances.lean` (namespace `HodgeDualSieve.Instances`):

| Lean theorem | Paper | Statement |
| --- | --- | --- |
| `toy_zero_verified` | Proposition, `prop:t0` | Toy candidate 0 is `verified` |
| `toy_four_falsified` | Proposition, `prop:t4` | Toy candidate 4 is `falsified` |
| `toy_three_residual` | Proposition, `prop:t3` | Toy candidate 3 is `residual` (and algebraic) |
| `toy_five_residual` | Proposition, `prop:t5` | Toy candidate 5 is `residual` (and non-algebraic) |
| `toy_all_verdicts_attained` | Proposition, `prop:tall` | All three verdicts are attained on the toy system |
| `toy_refine_strict` | Proposition, `prop:strict` | Candidate 3 is residual before and verified after adjoining the projection sieve |
| `toy_five_residual_after_refine` | Proposition, `prop:t5r` | Candidate 5 stays residual after refinement |
| `toy_filtration_stage_zero_residual` | Proposition, `prop:f0` | Stage 0 of the toy filtration: candidate 0 is residual |
| `toy_filtration_stage_one_verified` | Proposition, `prop:f1` | Stage 1 of the toy filtration: candidate 0 is verified |
| `toy_filtration_stage_two_verified` | Proposition, `prop:f2` | Stage 2 of the toy filtration: candidate 2 is verified |
| `toy_filtration_four_falsified` | Proposition, `prop:f4` | Candidate 4 is falsified at every stage of the toy filtration |

The instances are finite combinatorial models of the classifier logic, not geometric models of
Hodge classes on a variety.

Each of these 36 statements is locked in the Truth Gate: `HodgeDualSieve/Semantics.lean` gives an
independent `paper_claim_*` transcription of the sentence printed in the paper, a
`formal_claim_*`, a two-directional `intended_correspondence_*`, and a public `*_locked`
theorem obtained through `.mp`.

## Scope

The Lean development certifies the classifier logic of the dual-sieve architecture for abstract
residual candidate systems. It does not formalize Hodge structures, algebraic cycles, or the
geometric content of Certificates I–III, and it neither proves nor disproves the Hodge conjecture.

## Build

Prerequisites: [`elan`](https://github.com/leanprover/elan). The toolchain is pinned in
`lean-toolchain` (`leanprover/lean4:v4.22.0`) and dependencies in `lake-manifest.json`.

```bash
git clone https://github.com/BenFrohman/Hodge-Dual-Sieve.git
cd Hodge-Dual-Sieve
lake exe cache get   # download prebuilt Mathlib oleans
lake build
```

Reproduce the CI checks locally:

```bash
python3 scripts/check_no_sorry.py
lake env lean scripts/AxiomAudit.lean
bash scripts/verify-lock.sh
```

Build the paper (any TeX distribution with BibTeX):

```bash
cd paper
pdflatex dual_sieve_hodge.tex && bibtex dual_sieve_hodge && pdflatex dual_sieve_hodge.tex && pdflatex dual_sieve_hodge.tex
```

## Continuous integration

On every push and pull request to `main`:

- [`.github/workflows/ci.yml`](.github/workflows/ci.yml) installs the pinned toolchain, runs
  `lake build`, fails on `sorry` or warnings in the build log, scans every tracked `.lean` file
  for `sorry`, `admit`, `native_decide`, `sorryAx` and `axiom` declarations, scans the library
  for `Unit`/`True` placeholders, audits the axioms of every declaration, replays every library
  module through the kernel with `lean4checker`, compiles `paper/dual_sieve_hodge.tex`, checks
  that the PDF prints version 1.0.0 and the DOI, and uploads the logs and PDF as CI artifacts.
- [`.github/workflows/truth-gate.yml`](.github/workflows/truth-gate.yml) runs
  `scripts/verify-lock.sh`.
- [`.github/workflows/citation-check.yml`](.github/workflows/citation-check.yml) validates
  `CITATION.cff` and runs `scripts/citation_check.py --check`.

## Citation

If you use this repository or its preprint, please cite it. Citation metadata is provided in
[`CITATION.cff`](CITATION.cff); GitHub shows a **Cite this repository** button in the repository
sidebar, generated from that file, with APA and BibTeX formats.

```bibtex
@software{frohman2026_hodge_dual_sieve,
  author  = {Frohman, Benjamin Stanley},
  title   = {Hodge-Dual-Sieve: A Dual-Sieve Operational Architecture for Hodge Class Verification and Falsification},
  year    = {2026},
  version = {1.0.0},
  doi     = {10.5281/zenodo.25437286},
  url     = {https://github.com/BenFrohman/Hodge-Dual-Sieve},
  note    = {ORCID: 0009-0006-7068-3718. License: Apache-2.0}
}

@unpublished{frohman2026_dual_sieve_preprint,
  author  = {Frohman, Benjamin Stanley},
  title   = {A Dual-Sieve Operational Architecture for Hodge Class Verification and Falsification},
  year    = {2026},
  version = {1.0.0},
  doi     = {10.5281/zenodo.25437286},
  url     = {https://doi.org/10.5281/zenodo.25437286},
  note    = {Preprint, version 1.0.0. ORCID: 0009-0006-7068-3718}
}
```

Zenodo DOI: [10.5281/zenodo.25437286](https://doi.org/10.5281/zenodo.25437286) (version 1.0.0).

Citation metadata, the README citation section and the paper bibliography are checked on every push
and pull request by [`.github/workflows/citation-check.yml`](.github/workflows/citation-check.yml).
To run the same checks locally:

```bash
python3 scripts/citation_check.py --check
```

## License

- Lean sources, build configuration and scripts: [Apache License 2.0](LICENSE).
- Preprint in `paper/`: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

Copyright (c) 2026 Benjamin Stanley Frohman. See [NOTICE](NOTICE).

## Acknowledgment

AI assistance (Grok) was used in drafting and repository setup under the author's direction.
All mathematical content, formalization decisions and authorship are solely those of
Benjamin Stanley Frohman.
