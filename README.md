# Dual-Sieve Architecture for the Hodge Conjecture

[![CI](https://github.com/BenFrohman/Hodge-Dual-Sieve/actions/workflows/ci.yml/badge.svg)](https://github.com/BenFrohman/Hodge-Dual-Sieve/actions/workflows/ci.yml)
[![License](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](https://opensource.org/licenses/Apache-2.0)
[![Lean](https://img.shields.io/badge/Lean-4.22.0-orange.svg)](https://leanprover.github.io/)

**Author:** Benjamin Stanley Frohman

A dual-sieve operational architecture for constructive verification and potential falsification of residual Hodge classes. Motivated by computational irreducibility and pockets of superficial reducibility.

**This is not a proof of the Hodge conjecture.** The Clay Millennium Prize Problem remains open.

## Contents

- [`paper/dual_sieve_hodge.tex`](paper/dual_sieve_hodge.tex) — Academic preprint formalizing the dual-sieve architecture, including the Coarse-Graining Projection certificate on \(K3^{[2]}\) fourfolds.
- Lean 4 formalization skeleton under the `HodgeDualSieve` package.

## Build

```bash
git clone https://github.com/BenFrohman/Hodge-Dual-Sieve.git
cd Hodge-Dual-Sieve
elan override set leanprover/lean4:v4.22.0
lake update
lake build
```

Open the project folder in VS Code with the Lean 4 extension / InfoView.

## License

Apache License 2.0. See [LICENSE](LICENSE).

AI assistance was used in drafting under the author's direction. All mathematical content, formalization decisions, and authorship are the sole responsibility of Benjamin Stanley Frohman.
