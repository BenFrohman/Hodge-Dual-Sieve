/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import HodgeDualSieve.Basic

/-!
# The dual-sieve architecture: Sieve A, Sieve B, compatibility, coarse-graining and the classifier

A **residual candidate system** `ResidualSystem C` equips a type `C` of candidate classes with
three predicates:

* `algebraic α` — the candidate `α` is algebraic (a rational linear combination of classes of
  algebraic cycles);
* `witness α` — **Sieve A**, the constructive algebraicity-witness sieve, accepts `α`
  (in the preprint: at least one of Certificate I, locality pruning; Certificate II, finite-order
  return; Certificate III, coarse-graining projection);
* `obstruction α` — **Sieve B**, the obstruction/falsification sieve, exhibits a non-algebraicity
  obstruction for `α`.

Every system carries the soundness fields of both sieves, and hence their compatibility.

The **three-way Dual-Sieve classifier** assigns to every candidate exactly one verdict:
`verified` (accepted by Sieve A), `falsified` (rejected by Sieve A and obstructed by Sieve B), or
`residual` (accepted by neither sieve; the irreducible remainder `F(X)` of the preprint).
-/

namespace HodgeDualSieve

universe u v

/-- A residual candidate system: candidate classes with algebraicity, the Sieve A witness
predicate and the Sieve B obstruction predicate, together with the soundness of both sieves. -/
structure ResidualSystem (C : Type u) where
  /-- `algebraic α` : the candidate class `α` is algebraic. -/
  algebraic : C → Prop
  /-- Sieve A: the constructive algebraicity-witness sieve accepts `α`. -/
  witness : C → Prop
  /-- Sieve B: the obstruction/falsification sieve exhibits an obstruction for `α`. -/
  obstruction : C → Prop
  /-- Soundness of Sieve A: every witnessed candidate is algebraic. -/
  witness_sound : ∀ α, witness α → algebraic α
  /-- Soundness of Sieve B: every obstructed candidate is non-algebraic. -/
  obstruction_sound : ∀ α, obstruction α → ¬ algebraic α

variable {C : Type u} {D : Type v}

/-- **Compatibility** of Sieve A and Sieve B: no candidate is both witnessed and obstructed. -/
def Compatible (S : ResidualSystem C) : Prop :=
  ∀ α, S.witness α → S.obstruction α → False

/-- The verdicts of the three-way Dual-Sieve classifier. -/
inductive Verdict where
  | verified
  | falsified
  | residual
  deriving DecidableEq, Repr

/-! ## Soundness and compatibility -/

/-- **Soundness of Sieve A**: every candidate accepted by Sieve A is algebraic. -/
theorem sieveA_soundness (S : ResidualSystem C) (α : C) (h : S.witness α) : S.algebraic α :=
  S.witness_sound α h

/-- **Soundness of Sieve B**: every candidate obstructed by Sieve B is non-algebraic. -/
theorem sieveB_soundness (S : ResidualSystem C) (α : C) (h : S.obstruction α) :
    ¬ S.algebraic α :=
  S.obstruction_sound α h

/-- **Compatibility**: in every residual candidate system Sieve A and Sieve B are compatible. -/
theorem sieveA_sieveB_compatible (S : ResidualSystem C) : Compatible S :=
  fun α hA hB => S.obstruction_sound α hB (S.witness_sound α hA)

/-- **Mutual exclusivity**: a candidate accepted by Sieve A is not obstructed by Sieve B. -/
theorem witness_excludes_obstruction (S : ResidualSystem C) (α : C) (h : S.witness α) :
    ¬ S.obstruction α :=
  fun hB => sieveA_sieveB_compatible S α h hB

/-- **Non-contradiction**: no candidate is both certified algebraic by Sieve A and shown
non-algebraic by Sieve B. -/
theorem no_witness_and_obstruction (S : ResidualSystem C) :
    ¬ ∃ α, S.witness α ∧ S.obstruction α := by
  intro ⟨α, hA, hB⟩
  exact sieveA_sieveB_compatible S α hA hB

/-! ## The three-way classifier -/

/-- `verified`: Sieve A accepts the candidate. -/
def IsVerified (S : ResidualSystem C) (α : C) : Prop := S.witness α

/-- `falsified`: Sieve A rejects the candidate and Sieve B obstructs it. -/
def IsFalsified (S : ResidualSystem C) (α : C) : Prop := ¬ S.witness α ∧ S.obstruction α

/-- `residual`: neither sieve decides the candidate (the irreducible remainder `F(X)`). -/
def IsResidual (S : ResidualSystem C) (α : C) : Prop := ¬ S.witness α ∧ ¬ S.obstruction α

open Classical in
/-- The three-way Dual-Sieve classifier. -/
noncomputable def classify (S : ResidualSystem C) (α : C) : Verdict :=
  if S.witness α then Verdict.verified
  else if S.obstruction α then Verdict.falsified
  else Verdict.residual

theorem classify_eq_verified_iff (S : ResidualSystem C) (α : C) :
    classify S α = Verdict.verified ↔ IsVerified S α := by
  unfold classify IsVerified
  split
  · next h => exact ⟨fun _ => h, fun _ => rfl⟩
  · next h =>
    split
    · exact ⟨fun h' => Verdict.noConfusion h', fun h' => absurd h' h⟩
    · exact ⟨fun h' => Verdict.noConfusion h', fun h' => absurd h' h⟩

theorem classify_eq_falsified_iff (S : ResidualSystem C) (α : C) :
    classify S α = Verdict.falsified ↔ IsFalsified S α := by
  unfold classify IsFalsified
  split
  · next h => exact ⟨fun h' => Verdict.noConfusion h', fun h' => absurd h h'.1⟩
  · next h =>
    split
    · next hB => exact ⟨fun _ => ⟨h, hB⟩, fun _ => rfl⟩
    · next hB => exact ⟨fun h' => Verdict.noConfusion h', fun h' => absurd h'.2 hB⟩

theorem classify_eq_residual_iff (S : ResidualSystem C) (α : C) :
    classify S α = Verdict.residual ↔ IsResidual S α := by
  unfold classify IsResidual
  split
  · next h => exact ⟨fun h' => Verdict.noConfusion h', fun h' => absurd h h'.1⟩
  · next h =>
    split
    · next hB => exact ⟨fun h' => Verdict.noConfusion h', fun h' => absurd hB h'.2⟩
    · next hB => exact ⟨fun _ => ⟨h, hB⟩, fun _ => rfl⟩

/-- **Exclusivity of `verified` and `falsified`**. -/
theorem verified_not_falsified (S : ResidualSystem C) (α : C) :
    ¬ (IsVerified S α ∧ IsFalsified S α) :=
  fun h => h.2.1 h.1

/-- **Exclusivity of `verified` and `residual`**. -/
theorem verified_not_residual (S : ResidualSystem C) (α : C) :
    ¬ (IsVerified S α ∧ IsResidual S α) :=
  fun h => h.2.1 h.1

/-- **Exclusivity of `falsified` and `residual`**. -/
theorem falsified_not_residual (S : ResidualSystem C) (α : C) :
    ¬ (IsFalsified S α ∧ IsResidual S α) :=
  fun h => h.2.2 h.1.2

/-- **Exhaustiveness**: every candidate is verified, falsified or residual. -/
theorem classifier_exhaustive (S : ResidualSystem C) (α : C) :
    IsVerified S α ∨ IsFalsified S α ∨ IsResidual S α := by
  by_cases hA : S.witness α
  · exact Or.inl hA
  · by_cases hB : S.obstruction α
    · exact Or.inr (Or.inl ⟨hA, hB⟩)
    · exact Or.inr (Or.inr ⟨hA, hB⟩)

/-- **Exhaustive three-way partition**: every candidate is certified by Sieve A, falsified by
Sieve B, or lands in the irreducible residual class, and exactly one of these holds. -/
theorem classifier_partition (S : ResidualSystem C) (α : C) :
    (IsVerified S α ∨ IsFalsified S α ∨ IsResidual S α) ∧
      ¬ (IsVerified S α ∧ IsFalsified S α) ∧
      ¬ (IsVerified S α ∧ IsResidual S α) ∧
      ¬ (IsFalsified S α ∧ IsResidual S α) :=
  ⟨classifier_exhaustive S α, verified_not_falsified S α, verified_not_residual S α,
    falsified_not_residual S α⟩

/-- The classifier returns `verified`, `falsified` or `residual`, and the three cases are
characterised by the sieve predicates. -/
theorem classify_trichotomy (S : ResidualSystem C) (α : C) :
    (classify S α = Verdict.verified ∧ S.witness α) ∨
      (classify S α = Verdict.falsified ∧ ¬ S.witness α ∧ S.obstruction α) ∨
      (classify S α = Verdict.residual ∧ ¬ S.witness α ∧ ¬ S.obstruction α) := by
  rcases classifier_exhaustive S α with h | h | h
  · exact Or.inl ⟨(classify_eq_verified_iff S α).2 h, h⟩
  · exact Or.inr (Or.inl ⟨(classify_eq_falsified_iff S α).2 h, h⟩)
  · exact Or.inr (Or.inr ⟨(classify_eq_residual_iff S α).2 h, h⟩)

/-! ## Classifier soundness -/

/-- A verified candidate is algebraic. -/
theorem verified_algebraic (S : ResidualSystem C) (α : C) (h : IsVerified S α) :
    S.algebraic α :=
  S.witness_sound α h

/-- A falsified candidate is non-algebraic. -/
theorem falsified_not_algebraic (S : ResidualSystem C) (α : C) (h : IsFalsified S α) :
    ¬ S.algebraic α :=
  S.obstruction_sound α h.2

/-- **Localization of non-algebraicity**: every non-algebraic candidate is falsified or residual. -/
theorem nonalgebraic_falsified_or_residual (S : ResidualSystem C) (α : C)
    (h : ¬ S.algebraic α) : IsFalsified S α ∨ IsResidual S α := by
  have hA : ¬ S.witness α := fun hw => h (S.witness_sound α hw)
  by_cases hB : S.obstruction α
  · exact Or.inl ⟨hA, hB⟩
  · exact Or.inr ⟨hA, hB⟩

/-- **Remainder localization** (the preprint's logical-soundness statement): every non-algebraic
candidate that Sieve B does not obstruct lies in the irreducible remainder. -/
theorem nonalgebraic_unobstructed_residual (S : ResidualSystem C) (α : C)
    (h : ¬ S.algebraic α) (hB : ¬ S.obstruction α) : IsResidual S α :=
  ⟨fun hw => h (S.witness_sound α hw), hB⟩

/-- If the irreducible remainder is empty and Sieve B finds no obstruction, every candidate is
algebraic. -/
theorem algebraic_of_residual_empty (S : ResidualSystem C)
    (hF : ∀ α, ¬ IsResidual S α) (hB : ∀ α, ¬ S.obstruction α) (α : C) : S.algebraic α := by
  by_cases hw : S.witness α
  · exact S.witness_sound α hw
  · exact absurd (show IsResidual S α from ⟨hw, hB α⟩) (hF α)

/-! ## Coarse-graining -/

/-- A **coarse-graining** `π : C → D` from a fine residual candidate system `S` to a coarse one
`T`. It reflects algebraicity, and the coarse system is compatible with the fine one in both
directions: a fine witness pushes forward to a coarse witness, and a fine obstruction pulls back
from a coarse obstruction. Certificate III of the preprint (coarse-graining projection) is of this
kind: a class in the image of a correspondence pushforward inherits algebraicity from the
lower-complexity target. -/
structure CoarseGraining (S : ResidualSystem C) (T : ResidualSystem D) where
  /-- The coarse-graining map. -/
  project : C → D
  /-- Algebraicity of the coarse image implies algebraicity of the fine candidate. -/
  reflects_algebraic : ∀ α, T.algebraic (project α) → S.algebraic α
  /-- A fine Sieve A witness pushes forward to a coarse Sieve A witness. -/
  witness_push : ∀ α, S.witness α → T.witness (project α)
  /-- A coarse Sieve B obstruction pulls back to a fine Sieve B obstruction. -/
  obstruction_pull : ∀ α, T.obstruction (project α) → S.obstruction α

/-- The coarse-graining projection sieve: `α` is accepted when its coarse image is witnessed by
the coarse Sieve A. -/
def CoarseGraining.accepts {S : ResidualSystem C} {T : ResidualSystem D}
    (π : CoarseGraining S T) (α : C) : Prop :=
  T.witness (π.project α)

/-- **Soundness of the coarse-graining projection sieve**: every accepted candidate is algebraic. -/
theorem coarseGraining_soundness {S : ResidualSystem C} {T : ResidualSystem D}
    (π : CoarseGraining S T) (α : C) (h : π.accepts α) : S.algebraic α :=
  π.reflects_algebraic α (T.witness_sound _ h)

/-- **Coarse-graining invariance of Sieve A**: a fine witness is accepted by the projection sieve. -/
theorem coarseGraining_witness_invariant {S : ResidualSystem C} {T : ResidualSystem D}
    (π : CoarseGraining S T) (α : C) (h : S.witness α) : π.accepts α :=
  π.witness_push α h

/-- The candidate system obtained by adjoining the coarse-graining projection sieve to Sieve A. -/
def CoarseGraining.refine {S : ResidualSystem C} {T : ResidualSystem D}
    (π : CoarseGraining S T) : ResidualSystem C where
  algebraic := S.algebraic
  witness α := S.witness α ∨ π.accepts α
  obstruction := S.obstruction
  witness_sound α h := h.elim (S.witness_sound α) (coarseGraining_soundness π α)
  obstruction_sound := S.obstruction_sound

/-- **Coarse-graining monotonicity of Sieve A**: adjoining the projection sieve can only enlarge
the set of verified candidates. -/
theorem coarseGraining_verified_mono {S : ResidualSystem C} {T : ResidualSystem D}
    (π : CoarseGraining S T) (α : C) (h : IsVerified S α) : IsVerified π.refine α :=
  Or.inl h

/-- **Coarse-graining monotonicity of the residual class**: adjoining the projection sieve can
only shrink the irreducible remainder. -/
theorem coarseGraining_residual_mono {S : ResidualSystem C} {T : ResidualSystem D}
    (π : CoarseGraining S T) (α : C) (h : IsResidual π.refine α) : IsResidual S α :=
  ⟨fun hw => h.1 (Or.inl hw), h.2⟩

/-- **Coarse-graining monotonicity of the falsified class**: adjoining the projection sieve can
only shrink the falsified class. -/
theorem coarseGraining_falsified_mono {S : ResidualSystem C} {T : ResidualSystem D}
    (π : CoarseGraining S T) (α : C) (h : IsFalsified π.refine α) : IsFalsified S α :=
  ⟨fun hw => h.1 (Or.inl hw), h.2⟩

/-- **Coarse-graining invariance of verdicts**: a candidate verified by the fine Sieve A keeps
the verdict `verified` after refinement, and every candidate verified after refinement is
algebraic. -/
theorem coarseGraining_verdict_invariant {S : ResidualSystem C} {T : ResidualSystem D}
    (π : CoarseGraining S T) (α : C) (h : S.witness α) :
    classify π.refine α = Verdict.verified ∧ S.algebraic α :=
  ⟨(classify_eq_verified_iff π.refine α).2 (Or.inl h), S.witness_sound α h⟩

/-- Refinement never turns an algebraic verdict into a non-algebraic one: a candidate verified
after refinement is algebraic. -/
theorem coarseGraining_refine_verified_algebraic {S : ResidualSystem C} {T : ResidualSystem D}
    (π : CoarseGraining S T) (α : C) (h : IsVerified π.refine α) : S.algebraic α :=
  π.refine.witness_sound α h

/-! ## Certificate filtrations -/

/-- A **filtration of Sieve A certificates**: stages `stage n`, `n : Nat`, of the witness sieve,
monotone in `n` and sound at every stage. -/
structure CertificateFiltration (C : Type u) where
  /-- Algebraicity of candidates. -/
  algebraic : C → Prop
  /-- The Sieve B obstruction predicate. -/
  obstruction : C → Prop
  /-- The stage-`n` witness predicate of Sieve A. -/
  stage : Nat → C → Prop
  /-- Monotonicity: witnesses persist to later stages. -/
  stage_mono : ∀ n α, stage n α → stage (n + 1) α
  /-- Soundness of every stage. -/
  stage_sound : ∀ n α, stage n α → algebraic α
  /-- Soundness of Sieve B. -/
  obstruction_sound : ∀ α, obstruction α → ¬ algebraic α

/-- Witnesses persist along the filtration: stage `m` witnesses are stage `n` witnesses for
`m ≤ n`. -/
theorem CertificateFiltration.stage_le (F : CertificateFiltration C) {m n : Nat} (h : m ≤ n)
    (α : C) (hα : F.stage m α) : F.stage n α := by
  induction n with
  | zero =>
    have : m = 0 := Nat.le_zero.1 h
    subst this
    exact hα
  | succ k ih =>
    rcases Nat.lt_or_ge m (k + 1) with hlt | hge
    · exact F.stage_mono k α (ih (Nat.lt_succ_iff.1 hlt))
    · have : m = k + 1 := Nat.le_antisymm h hge
      subst this
      exact hα

/-- The residual candidate system at stage `n` of a filtration. -/
def CertificateFiltration.system (F : CertificateFiltration C) (n : Nat) : ResidualSystem C where
  algebraic := F.algebraic
  witness := F.stage n
  obstruction := F.obstruction
  witness_sound := F.stage_sound n
  obstruction_sound := F.obstruction_sound

/-- **Filtration monotonicity of the verified ledger**: the verified candidates at stage `m`
remain verified at every later stage `n ≥ m`. -/
theorem filtration_verified_mono (F : CertificateFiltration C) {m n : Nat} (h : m ≤ n) (α : C)
    (hv : IsVerified (F.system m) α) : IsVerified (F.system n) α :=
  F.stage_le h α hv

/-- **Filtration monotonicity of the irreducible remainder**: a candidate residual at stage `n`
was residual at every earlier stage `m ≤ n`. -/
theorem filtration_residual_antimono (F : CertificateFiltration C) {m n : Nat} (h : m ≤ n)
    (α : C) (hr : IsResidual (F.system n) α) : IsResidual (F.system m) α :=
  ⟨fun hw => hr.1 (F.stage_le h α hw), hr.2⟩

/-- **Filtration invariance of falsification**: the verdict `falsified` is never reversed by
later stages in the wrong direction; a candidate falsified at stage `n` was falsified at every
earlier stage. -/
theorem filtration_falsified_antimono (F : CertificateFiltration C) {m n : Nat} (h : m ≤ n)
    (α : C) (hf : IsFalsified (F.system n) α) : IsFalsified (F.system m) α :=
  ⟨fun hw => hf.1 (F.stage_le h α hw), hf.2⟩

end HodgeDualSieve
