/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import HodgeDualSieve.Core

/-!
# Concrete instances

Finite, fully decidable instances showing that the structures of `HodgeDualSieve.Core` are
inhabited and that each verdict of the classifier is attained:

* `toySystem` on six candidates `0, …, 5`: `0, 1, 2, 3` are algebraic and `4, 5` are not;
  Sieve A witnesses `0, 1, 2`; Sieve B obstructs `4`. Candidate `0` is verified, `4` is
  falsified, and `3` (algebraic but unwitnessed) and `5` (non-algebraic but unobstructed) are
  residual.
* `coarseSystem` on four coarse candidates, with the coarse-graining `toyProject : Fin 6 → Fin 4`.
  The projection sieve accepts candidate `3`, which the fine Sieve A does not witness, so the
  refinement strictly enlarges the verified ledger and strictly shrinks the residual class.
* `toyFiltration`: stage `0` has no witnesses, stage `1` witnesses `0`, and stages `≥ 2`
  witness `0, 1, 2`.

These are finite combinatorial models of the classifier logic. They are not geometric models of
Hodge classes on a variety.
-/

namespace HodgeDualSieve
namespace Instances

/-- The six toy candidates. -/
abbrev ToyCand := Fin 6

/-- The toy residual candidate system. -/
def toySystem : ResidualSystem ToyCand where
  algebraic α := α.val < 4
  witness α := α.val < 3
  obstruction α := α.val = 4
  witness_sound α h := Nat.lt_trans h (by decide)
  obstruction_sound α h := by
    have h' : α.val = 4 := h
    show ¬ α.val < 4
    omega

/-- Candidate `0` is verified. -/
theorem toy_zero_verified : classify toySystem 0 = Verdict.verified :=
  (classify_eq_verified_iff _ _).2 (show (0 : Fin 6).val < 3 by decide)

/-- Candidate `4` is falsified. -/
theorem toy_four_falsified : classify toySystem 4 = Verdict.falsified :=
  (classify_eq_falsified_iff _ _).2
    ⟨show ¬ (4 : Fin 6).val < 3 by decide, show (4 : Fin 6).val = 4 by decide⟩

/-- Candidate `3` (algebraic, unwitnessed, unobstructed) is residual. -/
theorem toy_three_residual : classify toySystem 3 = Verdict.residual :=
  (classify_eq_residual_iff _ _).2
    ⟨show ¬ (3 : Fin 6).val < 3 by decide, show ¬ (3 : Fin 6).val = 4 by decide⟩

/-- Candidate `5` (non-algebraic, unobstructed) is residual. -/
theorem toy_five_residual : classify toySystem 5 = Verdict.residual :=
  (classify_eq_residual_iff _ _).2
    ⟨show ¬ (5 : Fin 6).val < 3 by decide, show ¬ (5 : Fin 6).val = 4 by decide⟩

/-- Candidate `3` is algebraic although it is residual. -/
theorem toy_three_algebraic : toySystem.algebraic 3 := show (3 : Fin 6).val < 4 by decide

/-- Candidate `5` is non-algebraic and residual. -/
theorem toy_five_not_algebraic : ¬ toySystem.algebraic 5 := show ¬ (5 : Fin 6).val < 4 by decide

/-- All three verdicts are attained on the toy system. -/
theorem toy_all_verdicts_attained :
    (∃ α, classify toySystem α = Verdict.verified) ∧
      (∃ α, classify toySystem α = Verdict.falsified) ∧
      (∃ α, classify toySystem α = Verdict.residual) :=
  ⟨⟨0, toy_zero_verified⟩, ⟨4, toy_four_falsified⟩, ⟨3, toy_three_residual⟩⟩

/-- The toy system is compatible. -/
theorem toy_compatible : Compatible toySystem := sieveA_sieveB_compatible toySystem

/-! ## Coarse-graining instance -/

/-- The four coarse candidates. -/
abbrev CoarseCand := Fin 4

/-- The coarse residual candidate system: `0, 1` algebraic, `2, 3` not; Sieve A witnesses
`0, 1`; Sieve B obstructs `2`. -/
def coarseSystem : ResidualSystem CoarseCand where
  algebraic β := β.val < 2
  witness β := β.val < 2
  obstruction β := β.val = 2
  witness_sound _ h := h
  obstruction_sound β h := by
    have h' : β.val = 2 := h
    show ¬ β.val < 2
    omega

/-- The coarse-graining map: `0, 1, 2, 3 ↦ 0`, `4 ↦ 2`, `5 ↦ 3`. -/
def toyProject (α : ToyCand) : CoarseCand :=
  if α.val < 4 then 0 else if α.val = 4 then 2 else 3

/-- The coarse-graining from the toy system to the coarse system. -/
def toyCoarseGraining : CoarseGraining toySystem coarseSystem where
  project := toyProject
  reflects_algebraic := by
    intro α h
    revert h
    dsimp [coarseSystem, toySystem, toyProject]
    revert α
    decide
  witness_push := by
    intro α h
    revert h
    dsimp [coarseSystem, toySystem, toyProject]
    revert α
    decide
  obstruction_pull := by
    intro α h
    revert h
    dsimp [coarseSystem, toySystem, toyProject]
    revert α
    decide

/-- The projection sieve accepts candidate `3`. -/
theorem toy_three_projection_accepts : toyCoarseGraining.accepts 3 :=
  show (toyProject 3).val < 2 by decide

/-- The fine Sieve A does not witness candidate `3`. -/
theorem toy_three_not_witnessed : ¬ toySystem.witness 3 :=
  show ¬ (3 : Fin 6).val < 3 by decide

/-- After adjoining the projection sieve, candidate `3` is verified. -/
theorem toy_three_verified_after_refine :
    classify toyCoarseGraining.refine 3 = Verdict.verified :=
  (classify_eq_verified_iff _ _).2 (Or.inr toy_three_projection_accepts)

/-- The projection sieve does not accept candidate `5`. -/
theorem toy_five_projection_rejects : ¬ toyCoarseGraining.accepts 5 :=
  show ¬ (toyProject 5).val < 2 by decide

/-- Candidate `5` stays residual after refinement. -/
theorem toy_five_residual_after_refine :
    classify toyCoarseGraining.refine 5 = Verdict.residual :=
  (classify_eq_residual_iff _ _).2
    ⟨fun h => h.elim (show ¬ toySystem.witness 5 from show ¬ (5 : Fin 6).val < 3 by decide) toy_five_projection_rejects,
      show ¬ toySystem.obstruction 5 from show ¬ (5 : Fin 6).val = 4 by decide⟩

/-- Candidate `4` stays falsified after refinement. -/
theorem toy_four_falsified_after_refine :
    classify toyCoarseGraining.refine 4 = Verdict.falsified :=
  (classify_eq_falsified_iff _ _).2
    ⟨fun h => h.elim (show ¬ toySystem.witness 4 from show ¬ (4 : Fin 6).val < 3 by decide)
          (show ¬ toyCoarseGraining.accepts 4 from show ¬ (toyProject 4).val < 2 by decide),
      show toySystem.obstruction 4 from show (4 : Fin 6).val = 4 by decide⟩

/-- The refinement strictly enlarges the verified ledger: candidate `3` is residual before and
verified after. -/
theorem toy_refine_strict :
    IsResidual toySystem 3 ∧ IsVerified toyCoarseGraining.refine 3 :=
  ⟨(classify_eq_residual_iff _ _).1 toy_three_residual,
    (classify_eq_verified_iff _ _).1 toy_three_verified_after_refine⟩

/-! ## Filtration instance -/

/-- A three-phase filtration of the toy system. -/
def toyFiltration : CertificateFiltration ToyCand where
  algebraic α := α.val < 4
  obstruction α := α.val = 4
  stage n α := (n = 1 ∧ α.val = 0) ∨ (2 ≤ n ∧ α.val < 3)
  stage_mono n α h := by
    rcases h with ⟨rfl, h0⟩ | ⟨h2, h3⟩
    · exact Or.inr ⟨by decide, by omega⟩
    · exact Or.inr ⟨by omega, h3⟩
  stage_sound n α h := by
    show α.val < 4
    rcases h with ⟨_, h0⟩ | ⟨_, h3⟩ <;> omega
  obstruction_sound α h := by
    have h' : α.val = 4 := h
    show ¬ α.val < 4
    omega

/-- At stage `0` nothing is witnessed, so candidate `0` is residual. -/
theorem toy_filtration_stage_zero_residual :
    classify (toyFiltration.system 0) 0 = Verdict.residual :=
  (classify_eq_residual_iff _ _).2
    ⟨by
      show ¬ ((0 = 1 ∧ (0 : Fin 6).val = 0) ∨ (2 ≤ 0 ∧ (0 : Fin 6).val < 3))
      omega,
     show ¬ (0 : Fin 6).val = 4 by decide⟩

/-- At stage `1` candidate `0` is verified. -/
theorem toy_filtration_stage_one_verified :
    classify (toyFiltration.system 1) 0 = Verdict.verified :=
  (classify_eq_verified_iff _ _).2
    (show (1 = 1 ∧ (0 : Fin 6).val = 0) ∨ (2 ≤ 1 ∧ (0 : Fin 6).val < 3) by decide)

/-- At stage `1` candidate `2` is still residual. -/
theorem toy_filtration_stage_one_two_residual :
    classify (toyFiltration.system 1) 2 = Verdict.residual :=
  (classify_eq_residual_iff _ _).2
    ⟨by
      show ¬ ((1 = 1 ∧ (2 : Fin 6).val = 0) ∨ (2 ≤ 1 ∧ (2 : Fin 6).val < 3))
      omega,
     show ¬ (2 : Fin 6).val = 4 by decide⟩

/-- At stage `2` candidate `2` is verified. -/
theorem toy_filtration_stage_two_verified :
    classify (toyFiltration.system 2) 2 = Verdict.verified :=
  (classify_eq_verified_iff _ _).2
    (show (2 = 1 ∧ (2 : Fin 6).val = 0) ∨ (2 ≤ 2 ∧ (2 : Fin 6).val < 3) by decide)

/-- Candidate `4` is falsified at every stage. -/
theorem toy_filtration_four_falsified (n : Nat) :
    classify (toyFiltration.system n) 4 = Verdict.falsified :=
  (classify_eq_falsified_iff _ _).2
    ⟨by
      show ¬ ((n = 1 ∧ (4 : Fin 6).val = 0) ∨ (2 ≤ n ∧ (4 : Fin 6).val < 3))
      omega,
     show (4 : Fin 6).val = 4 by decide⟩

end Instances
end HodgeDualSieve
