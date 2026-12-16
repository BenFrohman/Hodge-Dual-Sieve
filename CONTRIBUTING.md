# Contributing

Author and maintainer: Benjamin Stanley Frohman (ORCID 0009-0006-7068-3718).

- Open a pull request against `main`. The CI workflow (`.github/workflows/ci.yml`) must pass.
- Lean changes must build with the pinned toolchain in `lean-toolchain` and must not use
  `sorry`, `admit`, `native_decide`, or custom `axiom` declarations. Only the standard axioms
  `propext`, `Classical.choice` and `Quot.sound` are accepted.
- Do not weaken theorem statements to make a proof go through.
- Keep the LaTeX preprint in `paper/` and make sure it compiles.
- Keep claims in documentation consistent with what the Lean kernel actually checks.
