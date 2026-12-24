/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Lean.Elab.Command
import HodgeDualSieve

/-!
# Whole-library axiom audit for the HodgeDualSieve library

For every non-internal declaration defined in a module named HodgeDualSieve or under
HodgeDualSieve., compute the axioms it depends on (collectAxioms). The command raises an
error (so that running this file exits non-zero) if

* any declaration depends on an axiom other than propext, Classical.choice, Quot.sound
  (this includes sorryAx from sorry/admit and Lean.ofReduceBool from native_decide),
* any axiom is declared inside the audited modules, or
* no declaration is found (a vacuous audit).
-/

open Lean Elab Command

elab "#hodge_dual_sieve_audit" : command => do
  let env ← getEnv
  let std : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let root : Name := `HodgeDualSieve
  let mut nThm := 0
  let mut nDecl := 0
  let mut mods : Array Name := #[]
  let mut bad : Array String := #[]
  for (c, ci) in env.constants.toList do
    let some idx := env.getModuleIdxFor? c | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless root.isPrefixOf mod do continue
    if c.isInternal then continue
    unless mods.contains mod do mods := mods.push mod
    nDecl := nDecl + 1
    if ci matches .axiomInfo _ then
      bad := bad.push s!"axiom declaration: {c} ({mod})"
    if ci matches .thmInfo _ then
      nThm := nThm + 1
    let axs ← liftCoreM (collectAxioms c)
    IO.println s!"AXIOM AUDIT: {c} ({mod}) axioms: {axs.toList}"
    for a in axs do
      unless std.contains a do
        bad := bad.push s!"{c} ({mod}) depends on nonstandard axiom {a}"
  for m in (mods.map toString).qsort (· < ·) do
    IO.println s!"AXIOM AUDIT MODULE: {m}"
  IO.println s!"AXIOM AUDIT SUMMARY: modules: {mods.size}; declarations: {nDecl}; theorems: {nThm}; violations: {bad.size}"
  if nDecl == 0 then
    throwError "axiom audit found no declarations (vacuous audit)"
  if bad.isEmpty then
    IO.println "AXIOM AUDIT PASS: only propext, Classical.choice, Quot.sound; no sorryAx; no axiom declarations"
  else
    for b in bad do IO.println s!"AXIOM AUDIT FAIL: {b}"
    throwError m!"axiom audit failed with {bad.size} violation(s)"

#hodge_dual_sieve_audit
