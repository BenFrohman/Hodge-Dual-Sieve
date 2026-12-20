# Dual-Sieve Architecture for the Hodge Conjecture

[![CI](https://github.com/BenFrohman/Hodge-Dual-Sieve/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/BenFrohman/Hodge-Dual-Sieve/actions/workflows/ci.yml)
[![Lean 4.22.0](https://img.shields.io/badge/Lean-4.22.0-blue.svg)](lean-toolchain)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)
[![Paper: CC BY 4.0](https://img.shields.io/badge/Paper-CC_BY_4.0-lightgrey.svg)](https://creativecommons.org/licenses/by/4.0/)

**Author:** Benjamin Stanley Frohman · ORCID [0009-0006-7068-3718](https://orcid.org/0009-0006-7068-3718) · Independent Researcher, Texas, United States

This repository contains Benjamin Stanley Frohman's **dual-sieve operational architecture** for
the verification and potential falsification of residual Hodge classes: three constructive
certificates (locality pruning, finite-order return, and coarse-graining projection) that act as
sufficient conditions for algebraicity, together with the **irreducible remainder** on which any
non-constructive obstruction or counterexample search would have to concentrate.

The Lean development in this repository is a formalization skeleton containing placeholder definitions and one elementary theorem; Hodge classes, algebraic cycles, the three certificates, and the soundness argument of the paper are not yet formalized here (see [Formalization status](#formalization-status)).

## Contents

| Path | Description |
| --- | --- |
| [`paper/dual_sieve_hodge.tex`](paper/dual_sieve_hodge.tex) | LaTeX preprint: *A Dual-Sieve Operational Architecture for Hodge Class Verification and Falsification* |
| [`HodgeDualSieve.lean`](HodgeDualSieve.lean) | Lean 4 formalization skeleton (library `HodgeDualSieve`) |
| [`scripts/AxiomAudit.lean`](scripts/AxiomAudit.lean) | Whole-library axiom audit used by CI |
| [`scripts/check_no_sorry.py`](scripts/check_no_sorry.py) | Source scan for `sorry`, `admit`, `native_decide`, `sorryAx` and `axiom` declarations |
| [`paper/references.bib`](paper/references.bib) | BibTeX bibliography file |
| [`scripts/citation_check.py`](scripts/citation_check.py) | Citation metadata generator and checker (`CITATION.cff`, README citation section, bibliography and citation density) |
| [`.github/workflows/citation-check.yml`](.github/workflows/citation-check.yml) | GitHub Actions workflow running `cffconvert --validate` and `scripts/citation_check.py --check` |
| [`lakefile.toml`](lakefile.toml), [`lake-manifest.json`](lake-manifest.json), [`lean-toolchain`](lean-toolchain) | Build configuration; Lean `v4.22.0`, Mathlib `v4.22.0` pinned by manifest |
| [`.github/workflows/ci.yml`](.github/workflows/ci.yml) | GitHub Actions CI |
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
   fourfolds of `K3^[2]`-type).
3. **Archiving.** Record explicit cycle witnesses for classes that pass at least one certificate.
4. **Targeting.** Restrict non-constructive obstruction arguments to the irreducible remainder
   `F(X)`, the residual classes accepted by none of the certificates.

The paper's logical-soundness discussion argues that, because each certificate is meant to be a
sufficient condition for algebraicity, any non-algebraic residual Hodge class must lie in the
irreducible remainder. This is a research architecture described in the preprint; it is not
established by the current Lean skeleton.

## Formalization status

`HodgeDualSieve.lean` currently declares, in the namespace `HodgeDualSieve`:

| Declaration | What it is |
| --- | --- |
| `ResidualClass (X : Type*)` | Abbreviation for `Unit` — a placeholder, not a type of Hodge classes |
| `acceptsCoarseGraining` | Placeholder predicate, defined as `True` |
| `irreducibleRemainder` | Placeholder proposition, defined as `True` |
| `sieve_soundness` | `acceptsCoarseGraining () → True`, proved by `fun _ => trivial` |

Because the predicates are placeholders, `sieve_soundness` is elementary and carries no
geometric content. CI checks that the library builds with no `sorry` and depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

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
```

Build the paper (any TeX distribution, or [Tectonic](https://tectonic-typesetting.github.io/)):

```bash
cd paper
pdflatex dual_sieve_hodge.tex   # or: tectonic dual_sieve_hodge.tex
```

## Continuous integration

On every push and pull request to `main`, [`.github/workflows/ci.yml`](.github/workflows/ci.yml):

- installs `elan` and the Lean toolchain pinned in `lean-toolchain`;
- fetches the Mathlib cache and runs `lake build` against the pinned `lake-manifest.json`;
- fails if the build log reports `sorry`, and scans every tracked `.lean` file for `sorry`,
  `admit`, `native_decide`, `sorryAx` and `axiom` declarations;
- audits the axioms of every declaration in the `HodgeDualSieve` library and fails on anything
  other than `propext`, `Classical.choice` and `Quot.sound`;
- compiles `paper/dual_sieve_hodge.tex` and fails on LaTeX errors.

## Citation

If you use this repository or its preprint, please cite it. Citation metadata is provided in
[`CITATION.cff`](CITATION.cff); GitHub shows a **Cite this repository** button in the repository
sidebar, generated from that file, with APA and BibTeX formats.

```bibtex
@software{frohman2026_hodge_dual_sieve,
  author  = {Frohman, Benjamin Stanley},
  title   = {Hodge-Dual-Sieve: A Dual-Sieve Operational Architecture for Hodge Class Verification and Falsification},
  year    = {2026},
  url     = {https://github.com/BenFrohman/Hodge-Dual-Sieve},
  note    = {ORCID: 0009-0006-7068-3718. License: Apache-2.0}
}

@unpublished{frohman2026_dual_sieve_preprint,
  author = {Frohman, Benjamin Stanley},
  title  = {A Dual-Sieve Operational Architecture for Hodge Class Verification and Falsification},
  year   = {2026},
  note   = {Preprint, https://github.com/BenFrohman/Hodge-Dual-Sieve/blob/main/paper/dual_sieve_hodge.tex. ORCID: 0009-0006-7068-3718}
}
```

Zenodo DOI: draft staged with Zenodo Depositor (link to be added upon publication).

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
