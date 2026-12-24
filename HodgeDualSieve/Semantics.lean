/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import HodgeDualSieve.Instances

/-!
# Truth Gate: the semantics lock for `paper/dual_sieve_hodge.tex`

For every theorem or proposition that the paper states with a Lean name there is one lock entry
`<id>`, consisting of

* `paper_claim_<id>`: an independent transcription of the statement printed in the paper, written
  inside the `PAPER TRANSCRIPTION` region below. It spells out the predicates of the residual
  candidate system (`algebraic`, `witness`, `obstruction`), the coarse-graining data
  (`project` with its three compatibility conditions), the filtration stages, and the concrete
  numeric predicates of the finite instances, and it writes the classifier as an explicit
  nested conditional. It never mentions `formal_claim` and is never an alias of it;
* `formal_claim_<id>`: the statement of the Lean theorem;
* `intended_correspondence_<id> : formal_claim_<id> ↔ paper_claim_<id>`, proved in both
  directions with `constructor` (never `Iff.rfl`);
* the public theorem `<name>_locked : paper_claim_<id>`, obtained only as
  `(intended_correspondence_<id>).mp` applied to the Lean theorem.

`scripts/verify-lock.sh` checks all of this and pins it by sha256 in `truth-gate.lock.json`.

The locked statements concern the classifier logic of the dual-sieve architecture on abstract
residual candidate systems and on finite combinatorial instances. They neither prove nor
disprove the Hodge conjecture, and they do not formalize the geometric certificates.
-/

namespace HodgeDualSieve.Semantics

open Classical

-- BEGIN PAPER TRANSCRIPTION
/-- thm:sieveA: Let $S$ be a residual candidate system and let $\alpha$ be a candidate class. If Sieve~A accepts $\alpha$, then $\alpha$ is algebraic.
@paper: paper/dual_sieve_hodge.tex
@sha256: 494f49f8df98b9a63620647110cd9c0da7eabcb07e6db6b25de3197dcc38f1dd
@quote: "Let $S$ be a residual candidate system and let $\alpha$ be a candidate class. If Sieve~A accepts $\alpha$, then $\alpha$ is algebraic." -/
def paper_claim_sieveA_soundness : Prop :=
  ∀ (C : Type) (algebraic witness obstruction : C → Prop),
    (∀ α, witness α → algebraic α) → (∀ α, obstruction α → ¬ algebraic α) →
    ∀ α, witness α → algebraic α

/-- thm:sieveB: Let $S$ be a residual candidate system and let $\alpha$ be a candidate class. If Sieve~B obstructs $\alpha$, then $\alpha$ is not algebraic.
@paper: paper/dual_sieve_hodge.tex
@sha256: 494f49f8df98b9a63620647110cd9c0da7eabcb07e6db6b25de3197dcc38f1dd
@quote: "Let $S$ be a residual candidate system and let $\alpha$ be a candidate class. If Sieve~B obstructs $\alpha$, then $\alpha$ is not algebraic." -/
def paper_claim_sieveB_soundness : Prop :=
  ∀ (C : Type) (algebraic witness obstruction : C → Prop),
    (∀ α, witness α → algebraic α) → (∀ α, obstruction α → ¬ algebraic α) →
    ∀ α, obstruction α → ¬ algebraic α

/-- thm:compat: In every residual candidate system, Sieve~A and Sieve~B are compatible: no candidate class is both accepted by Sieve~A and obstructed by Sieve~B.
@paper: paper/dual_sieve_hodge.tex
@sha256: 494f49f8df98b9a63620647110cd9c0da7eabcb07e6db6b25de3197dcc38f1dd
@quote: "In every residual candidate system, Sieve~A and Sieve~B are compatible: no candidate class is both accepted by Sieve~A and obstructed by Sieve~B." -/
def paper_claim_sieveA_sieveB_compatible : Prop :=
  ∀ (C : Type) (algebraic witness obstruction : C → Prop),
    (∀ α, witness α → algebraic α) → (∀ α, obstruction α → ¬ algebraic α) →
    ∀ α, witness α → obstruction α → False

/-- thm:excl: Let $S$ be a residual candidate system and let $\alpha$ be a candidate class. If Sieve~A accepts $\alpha$, then Sieve~B does not obstruct $\alpha$.
@paper: paper/dual_sieve_hodge.tex
@sha256: 494f49f8df98b9a63620647110cd9c0da7eabcb07e6db6b25de3197dcc38f1dd
@quote: "Let $S$ be a residual candidate system and let $\alpha$ be a candidate class. If Sieve~A accepts $\alpha$, then Sieve~B does not obstruct $\alpha$." -/
def paper_claim_witness_excludes_obstruction : Prop :=
  ∀ (C : Type) (algebraic witness obstruction : C → Prop),
    (∀ α, witness α → algebraic α) → (∀ α, obstruction α → ¬ algebraic α) →
    ∀ α, witness α → ¬ obstruction α

/-- thm:noncontra: For every residual candidate system, there is no candidate class that is both accepted by Sieve~A and obstructed by Sieve~B.
@paper: paper/dual_sieve_hodge.tex
@sha256: 494f49f8df98b9a63620647110cd9c0da7eabcb07e6db6b25de3197dcc38f1dd
@quote: "For every residual candidate system, there is no candidate class that is both accepted by Sieve~A and obstructed by Sieve~B." -/
def paper_claim_no_witness_and_obstruction : Prop :=
  ∀ (C : Type) (algebraic witness obstruction : C → Prop),
    (∀ α, witness α → algebraic α) → (∀ α, obstruction α → ¬ algebraic α) →
    ¬ ∃ α, witness α ∧ obstruction α

/-- thm:cv: The classifier returns verified on a candidate if and only if the candidate is verified.
@paper: paper/dual_sieve_hodge.tex
@sha256: 494f49f8df98b9a63620647110cd9c0da7eabcb07e6db6b25de3197dcc38f1dd
@quote: "The classifier returns verified on a candidate if and only if the candidate is verified." -/
def paper_claim_classify_eq_verified_iff : Prop :=
  ∀ (C : Type) (witness obstruction : C → Prop) (α : C),
    (if witness α then Verdict.verified else if obstruction α then Verdict.falsified
      else Verdict.residual) = Verdict.verified ↔ witness α

/-- thm:cf: The classifier returns falsified on a candidate if and only if the candidate is falsified.
@paper: paper/dual_sieve_hodge.tex
@sha256: 494f49f8df98b9a63620647110cd9c0da7eabcb07e6db6b25de3197dcc38f1dd
@quote: "The classifier returns falsified on a candidate if and only if the candidate is falsified." -/
def paper_claim_classify_eq_falsified_iff : Prop :=
  ∀ (C : Type) (witness obstruction : C → Prop) (α : C),
    (if witness α then Verdict.verified else if obstruction α then Verdict.falsified
      else Verdict.residual) = Verdict.falsified ↔ ¬ witness α ∧ obstruction α

/-- thm:cr: The classifier returns residual on a candidate if and only if the candidate is residual.
@paper: paper/dual_sieve_hodge.tex
@sha256: 494f49f8df98b9a63620647110cd9c0da7eabcb07e6db6b25de3197dcc38f1dd
@quote: "The classifier returns residual on a candidate if and only if the candidate is residual." -/
def paper_claim_classify_eq_residual_iff : Prop :=
  ∀ (C : Type) (witness obstruction : C → Prop) (α : C),
    (if witness α then Verdict.verified else if obstruction α then Verdict.falsified
      else Verdict.residual) = Verdict.residual ↔ ¬ witness α ∧ ¬ obstruction α

/-- thm:exhaustive: Every candidate class of a residual candidate system is verified, falsified, or residual.
@paper: paper/dual_sieve_hodge.tex
@sha256: 494f49f8df98b9a63620647110cd9c0da7eabcb07e6db6b25de3197dcc38f1dd
@quote: "Every candidate class of a residual candidate system is verified, falsified, or residual." -/
def paper_claim_classifier_exhaustive : Prop :=
  ∀ (C : Type) (witness obstruction : C → Prop) (α : C),
    witness α ∨ (¬ witness α ∧ obstruction α) ∨ (¬ witness α ∧ ¬ obstruction α)

/-- thm:partition: Every candidate class is certified by Sieve~A, falsified by Sieve~B, or lands in the irreducible residual class, and exactly one of these three alternatives holds.
@paper: paper/dual_sieve_hodge.tex
@sha256: 494f49f8df98b9a63620647110cd9c0da7eabcb07e6db6b25de3197dcc38f1dd
@quote: "Every candidate class is certified by Sieve~A, falsified by Sieve~B, or lands in the irreducible residual class, and exactly one of these three alternatives holds." -/
def paper_claim_classifier_partition : Prop :=
  ∀ (C : Type) (witness obstruction : C → Prop) (α : C),
    (witness α ∨ (¬ witness α ∧ obstruction α) ∨ (¬ witness α ∧ ¬ obstruction α)) ∧
      ¬ (witness α ∧ (¬ witness α ∧ obstruction α)) ∧
      ¬ (witness α ∧ (¬ witness α ∧ ¬ obstruction α)) ∧
      ¬ ((¬ witness α ∧ obstruction α) ∧ (¬ witness α ∧ ¬ obstruction α))

/-- thm:va: Every verified candidate class is algebraic.
@paper: paper/dual_sieve_hodge.tex
@sha256: 494f49f8df98b9a63620647110cd9c0da7eabcb07e6db6b25de3197dcc38f1dd
@quote: "Every verified candidate class is algebraic." -/
def paper_claim_verified_algebraic : Prop :=
  ∀ (C : Type) (algebraic witness obstruction : C → Prop),
    (∀ α, witness α → algebraic α) → (∀ α, obstruction α → ¬ algebraic α) →
    ∀ α, witness α → algebraic α

/-- thm:fna: Every falsified candidate class is non-algebraic.
@paper: paper/dual_sieve_hodge.tex
@sha256: 494f49f8df98b9a63620647110cd9c0da7eabcb07e6db6b25de3197dcc38f1dd
@quote: "Every falsified candidate class is non-algebraic." -/
def paper_claim_falsified_not_algebraic : Prop :=
  ∀ (C : Type) (algebraic witness obstruction : C → Prop),
    (∀ α, witness α → algebraic α) → (∀ α, obstruction α → ¬ algebraic α) →
    ∀ α, ¬ witness α ∧ obstruction α → ¬ algebraic α

/-- thm:nfr: Every non-algebraic candidate class is falsified or residual.
@paper: paper/dual_sieve_hodge.tex
@sha256: 494f49f8df98b9a63620647110cd9c0da7eabcb07e6db6b25de3197dcc38f1dd
@quote: "Every non-algebraic candidate class is falsified or residual." -/
def paper_claim_nonalgebraic_falsified_or_residual : Prop :=
  ∀ (C : Type) (algebraic witness obstruction : C → Prop),
    (∀ α, witness α → algebraic α) → (∀ α, obstruction α → ¬ algebraic α) →
    ∀ α, ¬ algebraic α →
      (¬ witness α ∧ obstruction α) ∨ (¬ witness α ∧ ¬ obstruction α)

/-- thm:nur: Every non-algebraic candidate class that is not obstructed by Sieve~B lies in the irreducible residual class.
@paper: paper/dual_sieve_hodge.tex
@sha256: 494f49f8df98b9a63620647110cd9c0da7eabcb07e6db6b25de3197dcc38f1dd
@quote: "Every non-algebraic candidate class that is not obstructed by Sieve~B lies in the irreducible residual class." -/
def paper_claim_nonalgebraic_unobstructed_residual : Prop :=
  ∀ (C : Type) (algebraic witness obstruction : C → Prop),
    (∀ α, witness α → algebraic α) → (∀ α, obstruction α → ¬ algebraic α) →
    ∀ α, ¬ algebraic α → ¬ obstruction α → ¬ witness α ∧ ¬ obstruction α

/-- thm:empty: If the irreducible residual class is empty and Sieve~B obstructs no candidate class, then every candidate class is algebraic.
@paper: paper/dual_sieve_hodge.tex
@sha256: 494f49f8df98b9a63620647110cd9c0da7eabcb07e6db6b25de3197dcc38f1dd
@quote: "If the irreducible residual class is empty and Sieve~B obstructs no candidate class, then every candidate class is algebraic." -/
def paper_claim_algebraic_of_residual_empty : Prop :=
  ∀ (C : Type) (algebraic witness obstruction : C → Prop),
    (∀ α, witness α → algebraic α) → (∀ α, obstruction α → ¬ algebraic α) →
    (∀ α, ¬ (¬ witness α ∧ ¬ obstruction α)) → (∀ α, ¬ obstruction α) → ∀ α, algebraic α

/-- thm:cgs: Let $\pi$ be a coarse-graining and let $\alpha$ be a fine candidate class. If the coarse-graining projection sieve accepts $\alpha$, then $\alpha$ is algebraic.
@paper: paper/dual_sieve_hodge.tex
@sha256: 494f49f8df98b9a63620647110cd9c0da7eabcb07e6db6b25de3197dcc38f1dd
@quote: "Let $\pi$ be a coarse-graining and let $\alpha$ be a fine candidate class. If the coarse-graining projection sieve accepts $\alpha$, then $\alpha$ is algebraic." -/
def paper_claim_coarseGraining_soundness : Prop :=
  ∀ (C D : Type) (fineAlgebraic fineWitness fineObstruction : C → Prop)
    (coarseAlgebraic coarseWitness coarseObstruction : D → Prop) (project : C → D),
    (∀ α, fineWitness α → fineAlgebraic α) → (∀ α, fineObstruction α → ¬ fineAlgebraic α) →
    (∀ β, coarseWitness β → coarseAlgebraic β) → (∀ β, coarseObstruction β → ¬ coarseAlgebraic β) →
    (∀ α, coarseAlgebraic (project α) → fineAlgebraic α) →
    (∀ α, fineWitness α → coarseWitness (project α)) →
    (∀ α, coarseObstruction (project α) → fineObstruction α) →
    ∀ α, coarseWitness (project α) → fineAlgebraic α

/-- thm:cgw: Let $\pi$ be a coarse-graining and let $\alpha$ be a fine candidate class. If the fine Sieve~A accepts $\alpha$, then the coarse-graining projection sieve accepts $\alpha$.
@paper: paper/dual_sieve_hodge.tex
@sha256: 494f49f8df98b9a63620647110cd9c0da7eabcb07e6db6b25de3197dcc38f1dd
@quote: "Let $\pi$ be a coarse-graining and let $\alpha$ be a fine candidate class. If the fine Sieve~A accepts $\alpha$, then the coarse-graining projection sieve accepts $\alpha$." -/
def paper_claim_coarseGraining_witness_invariant : Prop :=
  ∀ (C D : Type) (fineAlgebraic fineWitness fineObstruction : C → Prop)
    (coarseAlgebraic coarseWitness coarseObstruction : D → Prop) (project : C → D),
    (∀ α, fineWitness α → fineAlgebraic α) → (∀ α, fineObstruction α → ¬ fineAlgebraic α) →
    (∀ β, coarseWitness β → coarseAlgebraic β) → (∀ β, coarseObstruction β → ¬ coarseAlgebraic β) →
    (∀ α, coarseAlgebraic (project α) → fineAlgebraic α) →
    (∀ α, fineWitness α → coarseWitness (project α)) →
    (∀ α, coarseObstruction (project α) → fineObstruction α) →
    ∀ α, fineWitness α → coarseWitness (project α)

/-- thm:cgvm: Let $\pi$ be a coarse-graining. Every candidate class verified in the fine system is verified in the refinement of the fine system by $\pi$.
@paper: paper/dual_sieve_hodge.tex
@sha256: 494f49f8df98b9a63620647110cd9c0da7eabcb07e6db6b25de3197dcc38f1dd
@quote: "Let $\pi$ be a coarse-graining. Every candidate class verified in the fine system is verified in the refinement of the fine system by $\pi$." -/
def paper_claim_coarseGraining_verified_mono : Prop :=
  ∀ (C D : Type) (fineAlgebraic fineWitness fineObstruction : C → Prop)
    (coarseAlgebraic coarseWitness coarseObstruction : D → Prop) (project : C → D),
    (∀ α, fineWitness α → fineAlgebraic α) → (∀ α, fineObstruction α → ¬ fineAlgebraic α) →
    (∀ β, coarseWitness β → coarseAlgebraic β) → (∀ β, coarseObstruction β → ¬ coarseAlgebraic β) →
    (∀ α, coarseAlgebraic (project α) → fineAlgebraic α) →
    (∀ α, fineWitness α → coarseWitness (project α)) →
    (∀ α, coarseObstruction (project α) → fineObstruction α) →
    ∀ α, fineWitness α → fineWitness α ∨ coarseWitness (project α)

/-- thm:cgrm: Let $\pi$ be a coarse-graining. Every candidate class that is residual in the refinement of the fine system by $\pi$ is residual in the fine system.
@paper: paper/dual_sieve_hodge.tex
@sha256: 494f49f8df98b9a63620647110cd9c0da7eabcb07e6db6b25de3197dcc38f1dd
@quote: "Let $\pi$ be a coarse-graining. Every candidate class that is residual in the refinement of the fine system by $\pi$ is residual in the fine system." -/
def paper_claim_coarseGraining_residual_mono : Prop :=
  ∀ (C D : Type) (fineAlgebraic fineWitness fineObstruction : C → Prop)
    (coarseAlgebraic coarseWitness coarseObstruction : D → Prop) (project : C → D),
    (∀ α, fineWitness α → fineAlgebraic α) → (∀ α, fineObstruction α → ¬ fineAlgebraic α) →
    (∀ β, coarseWitness β → coarseAlgebraic β) → (∀ β, coarseObstruction β → ¬ coarseAlgebraic β) →
    (∀ α, coarseAlgebraic (project α) → fineAlgebraic α) →
    (∀ α, fineWitness α → coarseWitness (project α)) →
    (∀ α, coarseObstruction (project α) → fineObstruction α) →
    ∀ α, ¬ (fineWitness α ∨ coarseWitness (project α)) ∧ ¬ fineObstruction α →
      ¬ fineWitness α ∧ ¬ fineObstruction α

/-- thm:cgfm: Let $\pi$ be a coarse-graining. Every candidate class that is falsified in the refinement of the fine system by $\pi$ is falsified in the fine system.
@paper: paper/dual_sieve_hodge.tex
@sha256: 494f49f8df98b9a63620647110cd9c0da7eabcb07e6db6b25de3197dcc38f1dd
@quote: "Let $\pi$ be a coarse-graining. Every candidate class that is falsified in the refinement of the fine system by $\pi$ is falsified in the fine system." -/
def paper_claim_coarseGraining_falsified_mono : Prop :=
  ∀ (C D : Type) (fineAlgebraic fineWitness fineObstruction : C → Prop)
    (coarseAlgebraic coarseWitness coarseObstruction : D → Prop) (project : C → D),
    (∀ α, fineWitness α → fineAlgebraic α) → (∀ α, fineObstruction α → ¬ fineAlgebraic α) →
    (∀ β, coarseWitness β → coarseAlgebraic β) → (∀ β, coarseObstruction β → ¬ coarseAlgebraic β) →
    (∀ α, coarseAlgebraic (project α) → fineAlgebraic α) →
    (∀ α, fineWitness α → coarseWitness (project α)) →
    (∀ α, coarseObstruction (project α) → fineObstruction α) →
    ∀ α, ¬ (fineWitness α ∨ coarseWitness (project α)) ∧ fineObstruction α →
      ¬ fineWitness α ∧ fineObstruction α

/-- thm:cgvi: Let $\pi$ be a coarse-graining and let $\alpha$ be a fine candidate class. If the fine Sieve~A accepts $\alpha$, then the classifier of the refinement by $\pi$ returns verified on $\alpha$, and $\alpha$ is algebraic.
@paper: paper/dual_sieve_hodge.tex
@sha256: 494f49f8df98b9a63620647110cd9c0da7eabcb07e6db6b25de3197dcc38f1dd
@quote: "Let $\pi$ be a coarse-graining and let $\alpha$ be a fine candidate class. If the fine Sieve~A accepts $\alpha$, then the classifier of the refinement by $\pi$ returns verified on $\alpha$, and $\alpha$ is algebraic." -/
def paper_claim_coarseGraining_verdict_invariant : Prop :=
  ∀ (C D : Type) (fineAlgebraic fineWitness fineObstruction : C → Prop)
    (coarseAlgebraic coarseWitness coarseObstruction : D → Prop) (project : C → D),
    (∀ α, fineWitness α → fineAlgebraic α) → (∀ α, fineObstruction α → ¬ fineAlgebraic α) →
    (∀ β, coarseWitness β → coarseAlgebraic β) → (∀ β, coarseObstruction β → ¬ coarseAlgebraic β) →
    (∀ α, coarseAlgebraic (project α) → fineAlgebraic α) →
    (∀ α, fineWitness α → coarseWitness (project α)) →
    (∀ α, coarseObstruction (project α) → fineObstruction α) →
    ∀ α, fineWitness α →
      (if fineWitness α ∨ coarseWitness (project α) then Verdict.verified
        else if fineObstruction α then Verdict.falsified else Verdict.residual) = Verdict.verified ∧
      fineAlgebraic α

/-- thm:cgrv: Let $\pi$ be a coarse-graining. Every candidate class verified in the refinement by $\pi$ is algebraic.
@paper: paper/dual_sieve_hodge.tex
@sha256: 494f49f8df98b9a63620647110cd9c0da7eabcb07e6db6b25de3197dcc38f1dd
@quote: "Let $\pi$ be a coarse-graining. Every candidate class verified in the refinement by $\pi$ is algebraic." -/
def paper_claim_coarseGraining_refine_verified_algebraic : Prop :=
  ∀ (C D : Type) (fineAlgebraic fineWitness fineObstruction : C → Prop)
    (coarseAlgebraic coarseWitness coarseObstruction : D → Prop) (project : C → D),
    (∀ α, fineWitness α → fineAlgebraic α) → (∀ α, fineObstruction α → ¬ fineAlgebraic α) →
    (∀ β, coarseWitness β → coarseAlgebraic β) → (∀ β, coarseObstruction β → ¬ coarseAlgebraic β) →
    (∀ α, coarseAlgebraic (project α) → fineAlgebraic α) →
    (∀ α, fineWitness α → coarseWitness (project α)) →
    (∀ α, coarseObstruction (project α) → fineObstruction α) →
    ∀ α, fineWitness α ∨ coarseWitness (project α) → fineAlgebraic α

/-- thm:fvm: Let $F$ be a certificate filtration and let $m \le n$. Every candidate class verified at stage $m$ is verified at stage $n$.
@paper: paper/dual_sieve_hodge.tex
@sha256: 494f49f8df98b9a63620647110cd9c0da7eabcb07e6db6b25de3197dcc38f1dd
@quote: "Let $F$ be a certificate filtration and let $m \le n$. Every candidate class verified at stage $m$ is verified at stage $n$." -/
def paper_claim_filtration_verified_mono : Prop :=
  ∀ (C : Type) (algebraic obstruction : C → Prop) (stage : Nat → C → Prop),
    (∀ n α, stage n α → stage (n + 1) α) → (∀ n α, stage n α → algebraic α) →
    (∀ α, obstruction α → ¬ algebraic α) →
    ∀ m n, m ≤ n → ∀ α, stage m α → stage n α

/-- thm:fram: Let $F$ be a certificate filtration and let $m \le n$. Every candidate class that is residual at stage $n$ is residual at stage $m$.
@paper: paper/dual_sieve_hodge.tex
@sha256: 494f49f8df98b9a63620647110cd9c0da7eabcb07e6db6b25de3197dcc38f1dd
@quote: "Let $F$ be a certificate filtration and let $m \le n$. Every candidate class that is residual at stage $n$ is residual at stage $m$." -/
def paper_claim_filtration_residual_antimono : Prop :=
  ∀ (C : Type) (algebraic obstruction : C → Prop) (stage : Nat → C → Prop),
    (∀ n α, stage n α → stage (n + 1) α) → (∀ n α, stage n α → algebraic α) →
    (∀ α, obstruction α → ¬ algebraic α) →
    ∀ m n, m ≤ n → ∀ α, ¬ stage n α ∧ ¬ obstruction α → ¬ stage m α ∧ ¬ obstruction α

/-- thm:ffam: Let $F$ be a certificate filtration and let $m \le n$. Every candidate class that is falsified at stage $n$ is falsified at stage $m$.
@paper: paper/dual_sieve_hodge.tex
@sha256: 494f49f8df98b9a63620647110cd9c0da7eabcb07e6db6b25de3197dcc38f1dd
@quote: "Let $F$ be a certificate filtration and let $m \le n$. Every candidate class that is falsified at stage $n$ is falsified at stage $m$." -/
def paper_claim_filtration_falsified_antimono : Prop :=
  ∀ (C : Type) (algebraic obstruction : C → Prop) (stage : Nat → C → Prop),
    (∀ n α, stage n α → stage (n + 1) α) → (∀ n α, stage n α → algebraic α) →
    (∀ α, obstruction α → ¬ algebraic α) →
    ∀ m n, m ≤ n → ∀ α, ¬ stage n α ∧ obstruction α → ¬ stage m α ∧ obstruction α

/-- prop:t0: On the toy system, the classifier returns verified on candidate $0$.
@paper: paper/dual_sieve_hodge.tex
@sha256: 494f49f8df98b9a63620647110cd9c0da7eabcb07e6db6b25de3197dcc38f1dd
@quote: "On the toy system, the classifier returns verified on candidate $0$." -/
def paper_claim_toy_zero_verified : Prop :=
  (if (0 : Fin 6).val < 3 then Verdict.verified
      else if (0 : Fin 6).val = 4 then Verdict.falsified else Verdict.residual) = Verdict.verified

/-- prop:t4: On the toy system, the classifier returns falsified on candidate $4$.
@paper: paper/dual_sieve_hodge.tex
@sha256: 494f49f8df98b9a63620647110cd9c0da7eabcb07e6db6b25de3197dcc38f1dd
@quote: "On the toy system, the classifier returns falsified on candidate $4$." -/
def paper_claim_toy_four_falsified : Prop :=
  (if (4 : Fin 6).val < 3 then Verdict.verified
      else if (4 : Fin 6).val = 4 then Verdict.falsified else Verdict.residual) = Verdict.falsified

/-- prop:t3: On the toy system, the classifier returns residual on candidate $3$, which is algebraic.
@paper: paper/dual_sieve_hodge.tex
@sha256: 494f49f8df98b9a63620647110cd9c0da7eabcb07e6db6b25de3197dcc38f1dd
@quote: "On the toy system, the classifier returns residual on candidate $3$, which is algebraic." -/
def paper_claim_toy_three_residual : Prop :=
  (if (3 : Fin 6).val < 3 then Verdict.verified
      else if (3 : Fin 6).val = 4 then Verdict.falsified else Verdict.residual) = Verdict.residual ∧ (3 : Fin 6).val < 4

/-- prop:t5: On the toy system, the classifier returns residual on candidate $5$, which is not algebraic.
@paper: paper/dual_sieve_hodge.tex
@sha256: 494f49f8df98b9a63620647110cd9c0da7eabcb07e6db6b25de3197dcc38f1dd
@quote: "On the toy system, the classifier returns residual on candidate $5$, which is not algebraic." -/
def paper_claim_toy_five_residual : Prop :=
  (if (5 : Fin 6).val < 3 then Verdict.verified
      else if (5 : Fin 6).val = 4 then Verdict.falsified else Verdict.residual) = Verdict.residual ∧ ¬ (5 : Fin 6).val < 4

/-- prop:tall: On the toy system, each of the three verdicts verified, falsified and residual is attained.
@paper: paper/dual_sieve_hodge.tex
@sha256: 494f49f8df98b9a63620647110cd9c0da7eabcb07e6db6b25de3197dcc38f1dd
@quote: "On the toy system, each of the three verdicts verified, falsified and residual is attained." -/
def paper_claim_toy_all_verdicts_attained : Prop :=
  (∃ α : Fin 6, (if (α : Fin 6).val < 3 then Verdict.verified
      else if (α : Fin 6).val = 4 then Verdict.falsified else Verdict.residual) = Verdict.verified) ∧
      (∃ α : Fin 6, (if (α : Fin 6).val < 3 then Verdict.verified
      else if (α : Fin 6).val = 4 then Verdict.falsified else Verdict.residual) = Verdict.falsified) ∧
      (∃ α : Fin 6, (if (α : Fin 6).val < 3 then Verdict.verified
      else if (α : Fin 6).val = 4 then Verdict.falsified else Verdict.residual) = Verdict.residual)

/-- prop:strict: Candidate $3$ is residual on the toy system and verified in the refinement of the toy system by the coarse-graining; adjoining the projection sieve strictly enlarges the verified ledger.
@paper: paper/dual_sieve_hodge.tex
@sha256: 494f49f8df98b9a63620647110cd9c0da7eabcb07e6db6b25de3197dcc38f1dd
@quote: "Candidate $3$ is residual on the toy system and verified in the refinement of the toy system by the coarse-graining; adjoining the projection sieve strictly enlarges the verified ledger." -/
def paper_claim_toy_refine_strict : Prop :=
  let coarseMap : Fin 6 → Fin 4 := fun α => if α.val < 4 then 0 else if α.val = 4 then 2 else 3
  ¬ (3 : Fin 6).val < 3 ∧ ¬ (3 : Fin 6).val = 4 ∧
    ((3 : Fin 6).val < 3 ∨ (coarseMap 3).val < 2)

/-- prop:t5r: Candidate $5$ is residual in the refinement of the toy system by the coarse-graining.
@paper: paper/dual_sieve_hodge.tex
@sha256: 494f49f8df98b9a63620647110cd9c0da7eabcb07e6db6b25de3197dcc38f1dd
@quote: "Candidate $5$ is residual in the refinement of the toy system by the coarse-graining." -/
def paper_claim_toy_five_residual_after_refine : Prop :=
  let coarseMap : Fin 6 → Fin 4 := fun α => if α.val < 4 then 0 else if α.val = 4 then 2 else 3
  (if (5 : Fin 6).val < 3 ∨ (coarseMap 5).val < 2 then Verdict.verified
      else if (5 : Fin 6).val = 4 then Verdict.falsified else Verdict.residual) = Verdict.residual

/-- prop:f0: At stage $0$ of the toy filtration, the classifier returns residual on candidate $0$.
@paper: paper/dual_sieve_hodge.tex
@sha256: 494f49f8df98b9a63620647110cd9c0da7eabcb07e6db6b25de3197dcc38f1dd
@quote: "At stage $0$ of the toy filtration, the classifier returns residual on candidate $0$." -/
def paper_claim_toy_filtration_stage_zero_residual : Prop :=
  (if (0 = 1 ∧ (0 : Fin 6).val = 0) ∨ (2 ≤ 0 ∧ (0 : Fin 6).val < 3) then
        Verdict.verified
      else if (0 : Fin 6).val = 4 then Verdict.falsified else Verdict.residual) = Verdict.residual

/-- prop:f1: At stage $1$ of the toy filtration, the classifier returns verified on candidate $0$.
@paper: paper/dual_sieve_hodge.tex
@sha256: 494f49f8df98b9a63620647110cd9c0da7eabcb07e6db6b25de3197dcc38f1dd
@quote: "At stage $1$ of the toy filtration, the classifier returns verified on candidate $0$." -/
def paper_claim_toy_filtration_stage_one_verified : Prop :=
  (if (1 = 1 ∧ (0 : Fin 6).val = 0) ∨ (2 ≤ 1 ∧ (0 : Fin 6).val < 3) then
        Verdict.verified
      else if (0 : Fin 6).val = 4 then Verdict.falsified else Verdict.residual) = Verdict.verified

/-- prop:f2: At stage $2$ of the toy filtration, the classifier returns verified on candidate $2$.
@paper: paper/dual_sieve_hodge.tex
@sha256: 494f49f8df98b9a63620647110cd9c0da7eabcb07e6db6b25de3197dcc38f1dd
@quote: "At stage $2$ of the toy filtration, the classifier returns verified on candidate $2$." -/
def paper_claim_toy_filtration_stage_two_verified : Prop :=
  (if (2 = 1 ∧ (2 : Fin 6).val = 0) ∨ (2 ≤ 2 ∧ (2 : Fin 6).val < 3) then
        Verdict.verified
      else if (2 : Fin 6).val = 4 then Verdict.falsified else Verdict.residual) = Verdict.verified

/-- prop:f4: At every stage of the toy filtration, the classifier returns falsified on candidate $4$.
@paper: paper/dual_sieve_hodge.tex
@sha256: 494f49f8df98b9a63620647110cd9c0da7eabcb07e6db6b25de3197dcc38f1dd
@quote: "At every stage of the toy filtration, the classifier returns falsified on candidate $4$." -/
def paper_claim_toy_filtration_four_falsified : Prop :=
  ∀ n : Nat, (if (n = 1 ∧ (4 : Fin 6).val = 0) ∨ (2 ≤ n ∧ (4 : Fin 6).val < 3) then
        Verdict.verified
      else if (4 : Fin 6).val = 4 then Verdict.falsified else Verdict.residual) = Verdict.falsified

-- END PAPER TRANSCRIPTION

open Classical

/-- The statement of `HodgeDualSieve.sieveA_soundness`. -/
def formal_claim_sieveA_soundness : Prop :=
  ∀ (C : Type) (S : ResidualSystem C) (α : C), S.witness α → S.algebraic α

/-- Two-directional correspondence between `HodgeDualSieve.sieveA_soundness` and the paper transcription. -/
theorem intended_correspondence_sieveA_soundness :
    formal_claim_sieveA_soundness ↔ paper_claim_sieveA_soundness := by
  constructor
  · intro h C algebraic witness obstruction hA hB α hw
    exact h C ⟨algebraic, witness, obstruction, hA, hB⟩ α hw
  · intro _ C S α hw
    exact S.witness_sound α hw

/-- Public locked form of `HodgeDualSieve.sieveA_soundness`. -/
theorem sieveA_soundness_locked : paper_claim_sieveA_soundness :=
  (intended_correspondence_sieveA_soundness).mp @HodgeDualSieve.sieveA_soundness

/-- The statement of `HodgeDualSieve.sieveB_soundness`. -/
def formal_claim_sieveB_soundness : Prop :=
  ∀ (C : Type) (S : ResidualSystem C) (α : C), S.obstruction α → ¬ S.algebraic α

/-- Two-directional correspondence between `HodgeDualSieve.sieveB_soundness` and the paper transcription. -/
theorem intended_correspondence_sieveB_soundness :
    formal_claim_sieveB_soundness ↔ paper_claim_sieveB_soundness := by
  constructor
  · intro h C algebraic witness obstruction hA hB α hb
    exact h C ⟨algebraic, witness, obstruction, hA, hB⟩ α hb
  · intro _ C S α hb
    exact S.obstruction_sound α hb

/-- Public locked form of `HodgeDualSieve.sieveB_soundness`. -/
theorem sieveB_soundness_locked : paper_claim_sieveB_soundness :=
  (intended_correspondence_sieveB_soundness).mp @HodgeDualSieve.sieveB_soundness

/-- The statement of `HodgeDualSieve.sieveA_sieveB_compatible`. -/
def formal_claim_sieveA_sieveB_compatible : Prop :=
  ∀ (C : Type) (S : ResidualSystem C), Compatible S

/-- Two-directional correspondence between `HodgeDualSieve.sieveA_sieveB_compatible` and the paper transcription. -/
theorem intended_correspondence_sieveA_sieveB_compatible :
    formal_claim_sieveA_sieveB_compatible ↔ paper_claim_sieveA_sieveB_compatible := by
  constructor
  · intro h C algebraic witness obstruction hA hB α hw hb
    exact h C ⟨algebraic, witness, obstruction, hA, hB⟩ α hw hb
  · intro _ C S α hw hb
    exact S.obstruction_sound α hb (S.witness_sound α hw)

/-- Public locked form of `HodgeDualSieve.sieveA_sieveB_compatible`. -/
theorem sieveA_sieveB_compatible_locked : paper_claim_sieveA_sieveB_compatible :=
  (intended_correspondence_sieveA_sieveB_compatible).mp @HodgeDualSieve.sieveA_sieveB_compatible

/-- The statement of `HodgeDualSieve.witness_excludes_obstruction`. -/
def formal_claim_witness_excludes_obstruction : Prop :=
  ∀ (C : Type) (S : ResidualSystem C) (α : C), S.witness α → ¬ S.obstruction α

/-- Two-directional correspondence between `HodgeDualSieve.witness_excludes_obstruction` and the paper transcription. -/
theorem intended_correspondence_witness_excludes_obstruction :
    formal_claim_witness_excludes_obstruction ↔ paper_claim_witness_excludes_obstruction := by
  constructor
  · intro h C algebraic witness obstruction hA hB α hw hb
    exact h C ⟨algebraic, witness, obstruction, hA, hB⟩ α hw hb
  · intro _ C S α hw hb
    exact S.obstruction_sound α hb (S.witness_sound α hw)

/-- Public locked form of `HodgeDualSieve.witness_excludes_obstruction`. -/
theorem witness_excludes_obstruction_locked : paper_claim_witness_excludes_obstruction :=
  (intended_correspondence_witness_excludes_obstruction).mp @HodgeDualSieve.witness_excludes_obstruction

/-- The statement of `HodgeDualSieve.no_witness_and_obstruction`. -/
def formal_claim_no_witness_and_obstruction : Prop :=
  ∀ (C : Type) (S : ResidualSystem C), ¬ ∃ α, S.witness α ∧ S.obstruction α

/-- Two-directional correspondence between `HodgeDualSieve.no_witness_and_obstruction` and the paper transcription. -/
theorem intended_correspondence_no_witness_and_obstruction :
    formal_claim_no_witness_and_obstruction ↔ paper_claim_no_witness_and_obstruction := by
  constructor
  · intro h C algebraic witness obstruction hA hB ⟨α, hw, hb⟩
    exact h C ⟨algebraic, witness, obstruction, hA, hB⟩ ⟨α, hw, hb⟩
  · rintro _ C S ⟨α, hw, hb⟩
    exact S.obstruction_sound α hb (S.witness_sound α hw)

/-- Public locked form of `HodgeDualSieve.no_witness_and_obstruction`. -/
theorem no_witness_and_obstruction_locked : paper_claim_no_witness_and_obstruction :=
  (intended_correspondence_no_witness_and_obstruction).mp @HodgeDualSieve.no_witness_and_obstruction

/-- The statement of `HodgeDualSieve.classify_eq_verified_iff`. -/
def formal_claim_classify_eq_verified_iff : Prop :=
  ∀ (C : Type) (S : ResidualSystem C) (α : C), classify S α = Verdict.verified ↔ IsVerified S α

/-- Two-directional correspondence between `HodgeDualSieve.classify_eq_verified_iff` and the paper transcription. -/
theorem intended_correspondence_classify_eq_verified_iff :
    formal_claim_classify_eq_verified_iff ↔ paper_claim_classify_eq_verified_iff := by
  constructor
  · intro _ C witness obstruction α
    by_cases hw : witness α
    · simp [hw]
    · by_cases hb : obstruction α <;> simp [hw, hb]
  · intro _ C S α
    exact classify_eq_verified_iff S α

/-- Public locked form of `HodgeDualSieve.classify_eq_verified_iff`. -/
theorem classify_eq_verified_iff_locked : paper_claim_classify_eq_verified_iff :=
  (intended_correspondence_classify_eq_verified_iff).mp @HodgeDualSieve.classify_eq_verified_iff

/-- The statement of `HodgeDualSieve.classify_eq_falsified_iff`. -/
def formal_claim_classify_eq_falsified_iff : Prop :=
  ∀ (C : Type) (S : ResidualSystem C) (α : C), classify S α = Verdict.falsified ↔ IsFalsified S α

/-- Two-directional correspondence between `HodgeDualSieve.classify_eq_falsified_iff` and the paper transcription. -/
theorem intended_correspondence_classify_eq_falsified_iff :
    formal_claim_classify_eq_falsified_iff ↔ paper_claim_classify_eq_falsified_iff := by
  constructor
  · intro _ C witness obstruction α
    by_cases hw : witness α
    · simp [hw]
    · by_cases hb : obstruction α <;> simp [hw, hb]
  · intro _ C S α
    exact classify_eq_falsified_iff S α

/-- Public locked form of `HodgeDualSieve.classify_eq_falsified_iff`. -/
theorem classify_eq_falsified_iff_locked : paper_claim_classify_eq_falsified_iff :=
  (intended_correspondence_classify_eq_falsified_iff).mp @HodgeDualSieve.classify_eq_falsified_iff

/-- The statement of `HodgeDualSieve.classify_eq_residual_iff`. -/
def formal_claim_classify_eq_residual_iff : Prop :=
  ∀ (C : Type) (S : ResidualSystem C) (α : C), classify S α = Verdict.residual ↔ IsResidual S α

/-- Two-directional correspondence between `HodgeDualSieve.classify_eq_residual_iff` and the paper transcription. -/
theorem intended_correspondence_classify_eq_residual_iff :
    formal_claim_classify_eq_residual_iff ↔ paper_claim_classify_eq_residual_iff := by
  constructor
  · intro _ C witness obstruction α
    by_cases hw : witness α
    · simp [hw]
    · by_cases hb : obstruction α <;> simp [hw, hb]
  · intro _ C S α
    exact classify_eq_residual_iff S α

/-- Public locked form of `HodgeDualSieve.classify_eq_residual_iff`. -/
theorem classify_eq_residual_iff_locked : paper_claim_classify_eq_residual_iff :=
  (intended_correspondence_classify_eq_residual_iff).mp @HodgeDualSieve.classify_eq_residual_iff

/-- The statement of `HodgeDualSieve.classifier_exhaustive`. -/
def formal_claim_classifier_exhaustive : Prop :=
  ∀ (C : Type) (S : ResidualSystem C) (α : C),
    IsVerified S α ∨ IsFalsified S α ∨ IsResidual S α

/-- Two-directional correspondence between `HodgeDualSieve.classifier_exhaustive` and the paper transcription. -/
theorem intended_correspondence_classifier_exhaustive :
    formal_claim_classifier_exhaustive ↔ paper_claim_classifier_exhaustive := by
  constructor
  · intro _ C witness obstruction α
    by_cases hw : witness α
    · exact Or.inl hw
    · by_cases hb : obstruction α
      · exact Or.inr (Or.inl ⟨hw, hb⟩)
      · exact Or.inr (Or.inr ⟨hw, hb⟩)
  · intro _ C S α
    exact classifier_exhaustive S α

/-- Public locked form of `HodgeDualSieve.classifier_exhaustive`. -/
theorem classifier_exhaustive_locked : paper_claim_classifier_exhaustive :=
  (intended_correspondence_classifier_exhaustive).mp @HodgeDualSieve.classifier_exhaustive

/-- The statement of `HodgeDualSieve.classifier_partition`. -/
def formal_claim_classifier_partition : Prop :=
  ∀ (C : Type) (S : ResidualSystem C) (α : C),
    (IsVerified S α ∨ IsFalsified S α ∨ IsResidual S α) ∧
      ¬ (IsVerified S α ∧ IsFalsified S α) ∧
      ¬ (IsVerified S α ∧ IsResidual S α) ∧
      ¬ (IsFalsified S α ∧ IsResidual S α)

/-- Two-directional correspondence between `HodgeDualSieve.classifier_partition` and the paper transcription. -/
theorem intended_correspondence_classifier_partition :
    formal_claim_classifier_partition ↔ paper_claim_classifier_partition := by
  constructor
  · intro _ C witness obstruction α
    refine ⟨?_, fun h => h.2.1 h.1, fun h => h.2.1 h.1, fun h => h.2.2 h.1.2⟩
    by_cases hw : witness α
    · exact Or.inl hw
    · by_cases hb : obstruction α
      · exact Or.inr (Or.inl ⟨hw, hb⟩)
      · exact Or.inr (Or.inr ⟨hw, hb⟩)
  · intro _ C S α
    exact classifier_partition S α

/-- Public locked form of `HodgeDualSieve.classifier_partition`. -/
theorem classifier_partition_locked : paper_claim_classifier_partition :=
  (intended_correspondence_classifier_partition).mp @HodgeDualSieve.classifier_partition

/-- The statement of `HodgeDualSieve.verified_algebraic`. -/
def formal_claim_verified_algebraic : Prop :=
  ∀ (C : Type) (S : ResidualSystem C) (α : C), IsVerified S α → S.algebraic α

/-- Two-directional correspondence between `HodgeDualSieve.verified_algebraic` and the paper transcription. -/
theorem intended_correspondence_verified_algebraic :
    formal_claim_verified_algebraic ↔ paper_claim_verified_algebraic := by
  constructor
  · intro h C algebraic witness obstruction hA hB α hw
    exact h C ⟨algebraic, witness, obstruction, hA, hB⟩ α hw
  · intro _ C S α hw
    exact S.witness_sound α hw

/-- Public locked form of `HodgeDualSieve.verified_algebraic`. -/
theorem verified_algebraic_locked : paper_claim_verified_algebraic :=
  (intended_correspondence_verified_algebraic).mp @HodgeDualSieve.verified_algebraic

/-- The statement of `HodgeDualSieve.falsified_not_algebraic`. -/
def formal_claim_falsified_not_algebraic : Prop :=
  ∀ (C : Type) (S : ResidualSystem C) (α : C), IsFalsified S α → ¬ S.algebraic α

/-- Two-directional correspondence between `HodgeDualSieve.falsified_not_algebraic` and the paper transcription. -/
theorem intended_correspondence_falsified_not_algebraic :
    formal_claim_falsified_not_algebraic ↔ paper_claim_falsified_not_algebraic := by
  constructor
  · intro h C algebraic witness obstruction hA hB α hα
    exact h C ⟨algebraic, witness, obstruction, hA, hB⟩ α hα
  · intro _ C S α hα
    exact S.obstruction_sound α hα.2

/-- Public locked form of `HodgeDualSieve.falsified_not_algebraic`. -/
theorem falsified_not_algebraic_locked : paper_claim_falsified_not_algebraic :=
  (intended_correspondence_falsified_not_algebraic).mp @HodgeDualSieve.falsified_not_algebraic

/-- The statement of `HodgeDualSieve.nonalgebraic_falsified_or_residual`. -/
def formal_claim_nonalgebraic_falsified_or_residual : Prop :=
  ∀ (C : Type) (S : ResidualSystem C) (α : C),
    ¬ S.algebraic α → IsFalsified S α ∨ IsResidual S α

/-- Two-directional correspondence between `HodgeDualSieve.nonalgebraic_falsified_or_residual` and the paper transcription. -/
theorem intended_correspondence_nonalgebraic_falsified_or_residual :
    formal_claim_nonalgebraic_falsified_or_residual ↔ paper_claim_nonalgebraic_falsified_or_residual := by
  constructor
  · intro h C algebraic witness obstruction hA hB α hα
    exact h C ⟨algebraic, witness, obstruction, hA, hB⟩ α hα
  · intro _ C S α hα
    exact nonalgebraic_falsified_or_residual S α hα

/-- Public locked form of `HodgeDualSieve.nonalgebraic_falsified_or_residual`. -/
theorem nonalgebraic_falsified_or_residual_locked : paper_claim_nonalgebraic_falsified_or_residual :=
  (intended_correspondence_nonalgebraic_falsified_or_residual).mp @HodgeDualSieve.nonalgebraic_falsified_or_residual

/-- The statement of `HodgeDualSieve.nonalgebraic_unobstructed_residual`. -/
def formal_claim_nonalgebraic_unobstructed_residual : Prop :=
  ∀ (C : Type) (S : ResidualSystem C) (α : C),
    ¬ S.algebraic α → ¬ S.obstruction α → IsResidual S α

/-- Two-directional correspondence between `HodgeDualSieve.nonalgebraic_unobstructed_residual` and the paper transcription. -/
theorem intended_correspondence_nonalgebraic_unobstructed_residual :
    formal_claim_nonalgebraic_unobstructed_residual ↔ paper_claim_nonalgebraic_unobstructed_residual := by
  constructor
  · intro h C algebraic witness obstruction hA hB α hα hb
    exact h C ⟨algebraic, witness, obstruction, hA, hB⟩ α hα hb
  · intro _ C S α hα hb
    exact nonalgebraic_unobstructed_residual S α hα hb

/-- Public locked form of `HodgeDualSieve.nonalgebraic_unobstructed_residual`. -/
theorem nonalgebraic_unobstructed_residual_locked : paper_claim_nonalgebraic_unobstructed_residual :=
  (intended_correspondence_nonalgebraic_unobstructed_residual).mp @HodgeDualSieve.nonalgebraic_unobstructed_residual

/-- The statement of `HodgeDualSieve.algebraic_of_residual_empty`. -/
def formal_claim_algebraic_of_residual_empty : Prop :=
  ∀ (C : Type) (S : ResidualSystem C),
    (∀ α, ¬ IsResidual S α) → (∀ α, ¬ S.obstruction α) → ∀ α, S.algebraic α

/-- Two-directional correspondence between `HodgeDualSieve.algebraic_of_residual_empty` and the paper transcription. -/
theorem intended_correspondence_algebraic_of_residual_empty :
    formal_claim_algebraic_of_residual_empty ↔ paper_claim_algebraic_of_residual_empty := by
  constructor
  · intro h C algebraic witness obstruction hA hB hF hO α
    exact h C ⟨algebraic, witness, obstruction, hA, hB⟩ hF hO α
  · intro _ C S hF hO α
    exact algebraic_of_residual_empty S hF hO α

/-- Public locked form of `HodgeDualSieve.algebraic_of_residual_empty`. -/
theorem algebraic_of_residual_empty_locked : paper_claim_algebraic_of_residual_empty :=
  (intended_correspondence_algebraic_of_residual_empty).mp @HodgeDualSieve.algebraic_of_residual_empty

/-- The statement of `HodgeDualSieve.coarseGraining_soundness`. -/
def formal_claim_coarseGraining_soundness : Prop :=
  ∀ (C D : Type) (S : ResidualSystem C) (T : ResidualSystem D) (π : CoarseGraining S T), ∀ α : C, π.accepts α → S.algebraic α

/-- Two-directional correspondence between `HodgeDualSieve.coarseGraining_soundness` and the paper transcription. -/
theorem intended_correspondence_coarseGraining_soundness :
    formal_claim_coarseGraining_soundness ↔ paper_claim_coarseGraining_soundness := by
  constructor
  · intro h C D fineAlgebraic fineWitness fineObstruction coarseAlgebraic coarseWitness coarseObstruction project hfW hfO hcW hcO hr hp hq α hα
    let S : ResidualSystem C := ⟨fineAlgebraic, fineWitness, fineObstruction, hfW, hfO⟩
    let T : ResidualSystem D := ⟨coarseAlgebraic, coarseWitness, coarseObstruction, hcW, hcO⟩
    let mkπ : CoarseGraining S T := ⟨project, hr, hp, hq⟩
    exact h C D S T mkπ α hα
  · intro _ C D S T π α hα
    exact coarseGraining_soundness π α hα

/-- Public locked form of `HodgeDualSieve.coarseGraining_soundness`. -/
theorem coarseGraining_soundness_locked : paper_claim_coarseGraining_soundness :=
  (intended_correspondence_coarseGraining_soundness).mp @HodgeDualSieve.coarseGraining_soundness

/-- The statement of `HodgeDualSieve.coarseGraining_witness_invariant`. -/
def formal_claim_coarseGraining_witness_invariant : Prop :=
  ∀ (C D : Type) (S : ResidualSystem C) (T : ResidualSystem D) (π : CoarseGraining S T), ∀ α : C, S.witness α → π.accepts α

/-- Two-directional correspondence between `HodgeDualSieve.coarseGraining_witness_invariant` and the paper transcription. -/
theorem intended_correspondence_coarseGraining_witness_invariant :
    formal_claim_coarseGraining_witness_invariant ↔ paper_claim_coarseGraining_witness_invariant := by
  constructor
  · intro _ C D fineAlgebraic fineWitness fineObstruction coarseAlgebraic coarseWitness coarseObstruction project hfW hfO hcW hcO hr hp hq α hα
    let S : ResidualSystem C := ⟨fineAlgebraic, fineWitness, fineObstruction, hfW, hfO⟩
    let T : ResidualSystem D := ⟨coarseAlgebraic, coarseWitness, coarseObstruction, hcW, hcO⟩
    let mkπ : CoarseGraining S T := ⟨project, hr, hp, hq⟩
    exact hp α hα
  · intro _ C D S T π α hα
    exact coarseGraining_witness_invariant π α hα

/-- Public locked form of `HodgeDualSieve.coarseGraining_witness_invariant`. -/
theorem coarseGraining_witness_invariant_locked : paper_claim_coarseGraining_witness_invariant :=
  (intended_correspondence_coarseGraining_witness_invariant).mp @HodgeDualSieve.coarseGraining_witness_invariant

/-- The statement of `HodgeDualSieve.coarseGraining_verified_mono`. -/
def formal_claim_coarseGraining_verified_mono : Prop :=
  ∀ (C D : Type) (S : ResidualSystem C) (T : ResidualSystem D) (π : CoarseGraining S T), ∀ α : C, IsVerified S α → IsVerified π.refine α

/-- Two-directional correspondence between `HodgeDualSieve.coarseGraining_verified_mono` and the paper transcription. -/
theorem intended_correspondence_coarseGraining_verified_mono :
    formal_claim_coarseGraining_verified_mono ↔ paper_claim_coarseGraining_verified_mono := by
  constructor
  · intro _ C D fineAlgebraic fineWitness fineObstruction coarseAlgebraic coarseWitness coarseObstruction project hfW hfO hcW hcO hr hp hq α hα
    let S : ResidualSystem C := ⟨fineAlgebraic, fineWitness, fineObstruction, hfW, hfO⟩
    let T : ResidualSystem D := ⟨coarseAlgebraic, coarseWitness, coarseObstruction, hcW, hcO⟩
    let mkπ : CoarseGraining S T := ⟨project, hr, hp, hq⟩
    exact Or.inl hα
  · intro _ C D S T π α hα
    exact coarseGraining_verified_mono π α hα

/-- Public locked form of `HodgeDualSieve.coarseGraining_verified_mono`. -/
theorem coarseGraining_verified_mono_locked : paper_claim_coarseGraining_verified_mono :=
  (intended_correspondence_coarseGraining_verified_mono).mp @HodgeDualSieve.coarseGraining_verified_mono

/-- The statement of `HodgeDualSieve.coarseGraining_residual_mono`. -/
def formal_claim_coarseGraining_residual_mono : Prop :=
  ∀ (C D : Type) (S : ResidualSystem C) (T : ResidualSystem D) (π : CoarseGraining S T), ∀ α : C, IsResidual π.refine α → IsResidual S α

/-- Two-directional correspondence between `HodgeDualSieve.coarseGraining_residual_mono` and the paper transcription. -/
theorem intended_correspondence_coarseGraining_residual_mono :
    formal_claim_coarseGraining_residual_mono ↔ paper_claim_coarseGraining_residual_mono := by
  constructor
  · intro _ C D fineAlgebraic fineWitness fineObstruction coarseAlgebraic coarseWitness coarseObstruction project hfW hfO hcW hcO hr hp hq α hα
    let S : ResidualSystem C := ⟨fineAlgebraic, fineWitness, fineObstruction, hfW, hfO⟩
    let T : ResidualSystem D := ⟨coarseAlgebraic, coarseWitness, coarseObstruction, hcW, hcO⟩
    let mkπ : CoarseGraining S T := ⟨project, hr, hp, hq⟩
    exact ⟨fun hw => hα.1 (Or.inl hw), hα.2⟩
  · intro _ C D S T π α hα
    exact coarseGraining_residual_mono π α hα

/-- Public locked form of `HodgeDualSieve.coarseGraining_residual_mono`. -/
theorem coarseGraining_residual_mono_locked : paper_claim_coarseGraining_residual_mono :=
  (intended_correspondence_coarseGraining_residual_mono).mp @HodgeDualSieve.coarseGraining_residual_mono

/-- The statement of `HodgeDualSieve.coarseGraining_falsified_mono`. -/
def formal_claim_coarseGraining_falsified_mono : Prop :=
  ∀ (C D : Type) (S : ResidualSystem C) (T : ResidualSystem D) (π : CoarseGraining S T), ∀ α : C, IsFalsified π.refine α → IsFalsified S α

/-- Two-directional correspondence between `HodgeDualSieve.coarseGraining_falsified_mono` and the paper transcription. -/
theorem intended_correspondence_coarseGraining_falsified_mono :
    formal_claim_coarseGraining_falsified_mono ↔ paper_claim_coarseGraining_falsified_mono := by
  constructor
  · intro _ C D fineAlgebraic fineWitness fineObstruction coarseAlgebraic coarseWitness coarseObstruction project hfW hfO hcW hcO hr hp hq α hα
    let S : ResidualSystem C := ⟨fineAlgebraic, fineWitness, fineObstruction, hfW, hfO⟩
    let T : ResidualSystem D := ⟨coarseAlgebraic, coarseWitness, coarseObstruction, hcW, hcO⟩
    let mkπ : CoarseGraining S T := ⟨project, hr, hp, hq⟩
    exact ⟨fun hw => hα.1 (Or.inl hw), hα.2⟩
  · intro _ C D S T π α hα
    exact coarseGraining_falsified_mono π α hα

/-- Public locked form of `HodgeDualSieve.coarseGraining_falsified_mono`. -/
theorem coarseGraining_falsified_mono_locked : paper_claim_coarseGraining_falsified_mono :=
  (intended_correspondence_coarseGraining_falsified_mono).mp @HodgeDualSieve.coarseGraining_falsified_mono

/-- The statement of `HodgeDualSieve.coarseGraining_verdict_invariant`. -/
def formal_claim_coarseGraining_verdict_invariant : Prop :=
  ∀ (C D : Type) (S : ResidualSystem C) (T : ResidualSystem D) (π : CoarseGraining S T), ∀ α : C, S.witness α → classify π.refine α = Verdict.verified ∧ S.algebraic α

/-- Two-directional correspondence between `HodgeDualSieve.coarseGraining_verdict_invariant` and the paper transcription. -/
theorem intended_correspondence_coarseGraining_verdict_invariant :
    formal_claim_coarseGraining_verdict_invariant ↔ paper_claim_coarseGraining_verdict_invariant := by
  constructor
  · intro _ C D fineAlgebraic fineWitness fineObstruction coarseAlgebraic coarseWitness coarseObstruction project hfW hfO hcW hcO hr hp hq α hα
    let S : ResidualSystem C := ⟨fineAlgebraic, fineWitness, fineObstruction, hfW, hfO⟩
    let T : ResidualSystem D := ⟨coarseAlgebraic, coarseWitness, coarseObstruction, hcW, hcO⟩
    let mkπ : CoarseGraining S T := ⟨project, hr, hp, hq⟩
    exact ⟨by simp [hα], S.witness_sound α hα⟩
  · intro _ C D S T π α hα
    exact coarseGraining_verdict_invariant π α hα

/-- Public locked form of `HodgeDualSieve.coarseGraining_verdict_invariant`. -/
theorem coarseGraining_verdict_invariant_locked : paper_claim_coarseGraining_verdict_invariant :=
  (intended_correspondence_coarseGraining_verdict_invariant).mp @HodgeDualSieve.coarseGraining_verdict_invariant

/-- The statement of `HodgeDualSieve.coarseGraining_refine_verified_algebraic`. -/
def formal_claim_coarseGraining_refine_verified_algebraic : Prop :=
  ∀ (C D : Type) (S : ResidualSystem C) (T : ResidualSystem D) (π : CoarseGraining S T), ∀ α : C, IsVerified π.refine α → S.algebraic α

/-- Two-directional correspondence between `HodgeDualSieve.coarseGraining_refine_verified_algebraic` and the paper transcription. -/
theorem intended_correspondence_coarseGraining_refine_verified_algebraic :
    formal_claim_coarseGraining_refine_verified_algebraic ↔ paper_claim_coarseGraining_refine_verified_algebraic := by
  constructor
  · intro _ C D fineAlgebraic fineWitness fineObstruction coarseAlgebraic coarseWitness coarseObstruction project hfW hfO hcW hcO hr hp hq α hα
    let S : ResidualSystem C := ⟨fineAlgebraic, fineWitness, fineObstruction, hfW, hfO⟩
    let T : ResidualSystem D := ⟨coarseAlgebraic, coarseWitness, coarseObstruction, hcW, hcO⟩
    let mkπ : CoarseGraining S T := ⟨project, hr, hp, hq⟩
    exact hα.elim (S.witness_sound α) (fun h => hr α (T.witness_sound _ h))
  · intro _ C D S T π α hα
    exact coarseGraining_refine_verified_algebraic π α hα

/-- Public locked form of `HodgeDualSieve.coarseGraining_refine_verified_algebraic`. -/
theorem coarseGraining_refine_verified_algebraic_locked : paper_claim_coarseGraining_refine_verified_algebraic :=
  (intended_correspondence_coarseGraining_refine_verified_algebraic).mp @HodgeDualSieve.coarseGraining_refine_verified_algebraic

/-- The statement of `HodgeDualSieve.filtration_verified_mono`. -/
def formal_claim_filtration_verified_mono : Prop :=
  ∀ (C : Type) (F : CertificateFiltration C) (m n : Nat), m ≤ n →
    ∀ α : C, IsVerified (F.system m) α → IsVerified (F.system n) α

/-- Two-directional correspondence between `HodgeDualSieve.filtration_verified_mono` and the paper transcription. -/
theorem intended_correspondence_filtration_verified_mono :
    formal_claim_filtration_verified_mono ↔ paper_claim_filtration_verified_mono := by
  constructor
  · intro h C algebraic obstruction stage hm hs hb m n hmn α hα
    let mkF : CertificateFiltration C := ⟨algebraic, obstruction, stage, hm, hs, hb⟩
    exact h C mkF m n hmn α hα
  · intro _ C F m n hmn α hα
    exact filtration_verified_mono F hmn α hα

/-- Public locked form of `HodgeDualSieve.filtration_verified_mono`. -/
theorem filtration_verified_mono_locked : paper_claim_filtration_verified_mono :=
  (intended_correspondence_filtration_verified_mono).mp @HodgeDualSieve.filtration_verified_mono

/-- The statement of `HodgeDualSieve.filtration_residual_antimono`. -/
def formal_claim_filtration_residual_antimono : Prop :=
  ∀ (C : Type) (F : CertificateFiltration C) (m n : Nat), m ≤ n →
    ∀ α : C, IsResidual (F.system n) α → IsResidual (F.system m) α

/-- Two-directional correspondence between `HodgeDualSieve.filtration_residual_antimono` and the paper transcription. -/
theorem intended_correspondence_filtration_residual_antimono :
    formal_claim_filtration_residual_antimono ↔ paper_claim_filtration_residual_antimono := by
  constructor
  · intro h C algebraic obstruction stage hm hs hb m n hmn α hα
    let mkF : CertificateFiltration C := ⟨algebraic, obstruction, stage, hm, hs, hb⟩
    exact h C mkF m n hmn α hα
  · intro _ C F m n hmn α hα
    exact filtration_residual_antimono F hmn α hα

/-- Public locked form of `HodgeDualSieve.filtration_residual_antimono`. -/
theorem filtration_residual_antimono_locked : paper_claim_filtration_residual_antimono :=
  (intended_correspondence_filtration_residual_antimono).mp @HodgeDualSieve.filtration_residual_antimono

/-- The statement of `HodgeDualSieve.filtration_falsified_antimono`. -/
def formal_claim_filtration_falsified_antimono : Prop :=
  ∀ (C : Type) (F : CertificateFiltration C) (m n : Nat), m ≤ n →
    ∀ α : C, IsFalsified (F.system n) α → IsFalsified (F.system m) α

/-- Two-directional correspondence between `HodgeDualSieve.filtration_falsified_antimono` and the paper transcription. -/
theorem intended_correspondence_filtration_falsified_antimono :
    formal_claim_filtration_falsified_antimono ↔ paper_claim_filtration_falsified_antimono := by
  constructor
  · intro h C algebraic obstruction stage hm hs hb m n hmn α hα
    let mkF : CertificateFiltration C := ⟨algebraic, obstruction, stage, hm, hs, hb⟩
    exact h C mkF m n hmn α hα
  · intro _ C F m n hmn α hα
    exact filtration_falsified_antimono F hmn α hα

/-- Public locked form of `HodgeDualSieve.filtration_falsified_antimono`. -/
theorem filtration_falsified_antimono_locked : paper_claim_filtration_falsified_antimono :=
  (intended_correspondence_filtration_falsified_antimono).mp @HodgeDualSieve.filtration_falsified_antimono

/-- The statement of `HodgeDualSieve.Instances.toy_zero_verified`. -/
def formal_claim_toy_zero_verified : Prop :=
  classify Instances.toySystem 0 = Verdict.verified

/-- Two-directional correspondence between `HodgeDualSieve.Instances.toy_zero_verified` and the paper transcription. -/
theorem intended_correspondence_toy_zero_verified :
    formal_claim_toy_zero_verified ↔ paper_claim_toy_zero_verified := by
  constructor
  · intro _
    dsimp only [paper_claim_toy_zero_verified]
    decide
  · intro _
    exact Instances.toy_zero_verified

/-- Public locked form of `HodgeDualSieve.Instances.toy_zero_verified`. -/
theorem toy_zero_verified_locked : paper_claim_toy_zero_verified :=
  (intended_correspondence_toy_zero_verified).mp @HodgeDualSieve.Instances.toy_zero_verified

/-- The statement of `HodgeDualSieve.Instances.toy_four_falsified`. -/
def formal_claim_toy_four_falsified : Prop :=
  classify Instances.toySystem 4 = Verdict.falsified

/-- Two-directional correspondence between `HodgeDualSieve.Instances.toy_four_falsified` and the paper transcription. -/
theorem intended_correspondence_toy_four_falsified :
    formal_claim_toy_four_falsified ↔ paper_claim_toy_four_falsified := by
  constructor
  · intro _
    dsimp only [paper_claim_toy_four_falsified]
    decide
  · intro _
    exact Instances.toy_four_falsified

/-- Public locked form of `HodgeDualSieve.Instances.toy_four_falsified`. -/
theorem toy_four_falsified_locked : paper_claim_toy_four_falsified :=
  (intended_correspondence_toy_four_falsified).mp @HodgeDualSieve.Instances.toy_four_falsified

/-- The statement of `HodgeDualSieve.Instances.toy_three_residual`. -/
def formal_claim_toy_three_residual : Prop :=
  classify Instances.toySystem 3 = Verdict.residual ∧ Instances.toySystem.algebraic 3

/-- Two-directional correspondence between `HodgeDualSieve.Instances.toy_three_residual` and the paper transcription. -/
theorem intended_correspondence_toy_three_residual :
    formal_claim_toy_three_residual ↔ paper_claim_toy_three_residual := by
  constructor
  · intro _
    dsimp only [paper_claim_toy_three_residual]
    decide
  · intro _
    exact ⟨Instances.toy_three_residual, Instances.toy_three_algebraic⟩

/-- Public locked form of `HodgeDualSieve.Instances.toy_three_residual`. -/
theorem toy_three_residual_locked : paper_claim_toy_three_residual :=
  (intended_correspondence_toy_three_residual).mp
    ⟨HodgeDualSieve.Instances.toy_three_residual, HodgeDualSieve.Instances.toy_three_algebraic⟩

/-- The statement of `HodgeDualSieve.Instances.toy_five_residual`. -/
def formal_claim_toy_five_residual : Prop :=
  classify Instances.toySystem 5 = Verdict.residual ∧ ¬ Instances.toySystem.algebraic 5

/-- Two-directional correspondence between `HodgeDualSieve.Instances.toy_five_residual` and the paper transcription. -/
theorem intended_correspondence_toy_five_residual :
    formal_claim_toy_five_residual ↔ paper_claim_toy_five_residual := by
  constructor
  · intro _
    dsimp only [paper_claim_toy_five_residual]
    decide
  · intro _
    exact ⟨Instances.toy_five_residual, Instances.toy_five_not_algebraic⟩

/-- Public locked form of `HodgeDualSieve.Instances.toy_five_residual`. -/
theorem toy_five_residual_locked : paper_claim_toy_five_residual :=
  (intended_correspondence_toy_five_residual).mp
    ⟨HodgeDualSieve.Instances.toy_five_residual, HodgeDualSieve.Instances.toy_five_not_algebraic⟩

/-- The statement of `HodgeDualSieve.Instances.toy_all_verdicts_attained`. -/
def formal_claim_toy_all_verdicts_attained : Prop :=
  (∃ α, classify Instances.toySystem α = Verdict.verified) ∧
      (∃ α, classify Instances.toySystem α = Verdict.falsified) ∧
      (∃ α, classify Instances.toySystem α = Verdict.residual)

/-- Two-directional correspondence between `HodgeDualSieve.Instances.toy_all_verdicts_attained` and the paper transcription. -/
theorem intended_correspondence_toy_all_verdicts_attained :
    formal_claim_toy_all_verdicts_attained ↔ paper_claim_toy_all_verdicts_attained := by
  constructor
  · intro _
    dsimp only [paper_claim_toy_all_verdicts_attained]
    decide
  · intro _
    exact Instances.toy_all_verdicts_attained

/-- Public locked form of `HodgeDualSieve.Instances.toy_all_verdicts_attained`. -/
theorem toy_all_verdicts_attained_locked : paper_claim_toy_all_verdicts_attained :=
  (intended_correspondence_toy_all_verdicts_attained).mp @HodgeDualSieve.Instances.toy_all_verdicts_attained

/-- The statement of `HodgeDualSieve.Instances.toy_refine_strict`. -/
def formal_claim_toy_refine_strict : Prop :=
  IsResidual Instances.toySystem 3 ∧ IsVerified Instances.toyCoarseGraining.refine 3

/-- Two-directional correspondence between `HodgeDualSieve.Instances.toy_refine_strict` and the paper transcription. -/
theorem intended_correspondence_toy_refine_strict :
    formal_claim_toy_refine_strict ↔ paper_claim_toy_refine_strict := by
  constructor
  · intro _
    dsimp only [paper_claim_toy_refine_strict]
    decide
  · intro _
    exact Instances.toy_refine_strict

/-- Public locked form of `HodgeDualSieve.Instances.toy_refine_strict`. -/
theorem toy_refine_strict_locked : paper_claim_toy_refine_strict :=
  (intended_correspondence_toy_refine_strict).mp @HodgeDualSieve.Instances.toy_refine_strict

/-- The statement of `HodgeDualSieve.Instances.toy_five_residual_after_refine`. -/
def formal_claim_toy_five_residual_after_refine : Prop :=
  classify Instances.toyCoarseGraining.refine 5 = Verdict.residual

/-- Two-directional correspondence between `HodgeDualSieve.Instances.toy_five_residual_after_refine` and the paper transcription. -/
theorem intended_correspondence_toy_five_residual_after_refine :
    formal_claim_toy_five_residual_after_refine ↔ paper_claim_toy_five_residual_after_refine := by
  constructor
  · intro _
    dsimp only [paper_claim_toy_five_residual_after_refine]
    decide
  · intro _
    exact Instances.toy_five_residual_after_refine

/-- Public locked form of `HodgeDualSieve.Instances.toy_five_residual_after_refine`. -/
theorem toy_five_residual_after_refine_locked : paper_claim_toy_five_residual_after_refine :=
  (intended_correspondence_toy_five_residual_after_refine).mp @HodgeDualSieve.Instances.toy_five_residual_after_refine

/-- The statement of `HodgeDualSieve.Instances.toy_filtration_stage_zero_residual`. -/
def formal_claim_toy_filtration_stage_zero_residual : Prop :=
  classify (Instances.toyFiltration.system 0) 0 = Verdict.residual

/-- Two-directional correspondence between `HodgeDualSieve.Instances.toy_filtration_stage_zero_residual` and the paper transcription. -/
theorem intended_correspondence_toy_filtration_stage_zero_residual :
    formal_claim_toy_filtration_stage_zero_residual ↔ paper_claim_toy_filtration_stage_zero_residual := by
  constructor
  · intro _
    dsimp only [paper_claim_toy_filtration_stage_zero_residual]
    decide
  · intro _
    exact Instances.toy_filtration_stage_zero_residual

/-- Public locked form of `HodgeDualSieve.Instances.toy_filtration_stage_zero_residual`. -/
theorem toy_filtration_stage_zero_residual_locked : paper_claim_toy_filtration_stage_zero_residual :=
  (intended_correspondence_toy_filtration_stage_zero_residual).mp @HodgeDualSieve.Instances.toy_filtration_stage_zero_residual

/-- The statement of `HodgeDualSieve.Instances.toy_filtration_stage_one_verified`. -/
def formal_claim_toy_filtration_stage_one_verified : Prop :=
  classify (Instances.toyFiltration.system 1) 0 = Verdict.verified

/-- Two-directional correspondence between `HodgeDualSieve.Instances.toy_filtration_stage_one_verified` and the paper transcription. -/
theorem intended_correspondence_toy_filtration_stage_one_verified :
    formal_claim_toy_filtration_stage_one_verified ↔ paper_claim_toy_filtration_stage_one_verified := by
  constructor
  · intro _
    dsimp only [paper_claim_toy_filtration_stage_one_verified]
    decide
  · intro _
    exact Instances.toy_filtration_stage_one_verified

/-- Public locked form of `HodgeDualSieve.Instances.toy_filtration_stage_one_verified`. -/
theorem toy_filtration_stage_one_verified_locked : paper_claim_toy_filtration_stage_one_verified :=
  (intended_correspondence_toy_filtration_stage_one_verified).mp @HodgeDualSieve.Instances.toy_filtration_stage_one_verified

/-- The statement of `HodgeDualSieve.Instances.toy_filtration_stage_two_verified`. -/
def formal_claim_toy_filtration_stage_two_verified : Prop :=
  classify (Instances.toyFiltration.system 2) 2 = Verdict.verified

/-- Two-directional correspondence between `HodgeDualSieve.Instances.toy_filtration_stage_two_verified` and the paper transcription. -/
theorem intended_correspondence_toy_filtration_stage_two_verified :
    formal_claim_toy_filtration_stage_two_verified ↔ paper_claim_toy_filtration_stage_two_verified := by
  constructor
  · intro _
    dsimp only [paper_claim_toy_filtration_stage_two_verified]
    decide
  · intro _
    exact Instances.toy_filtration_stage_two_verified

/-- Public locked form of `HodgeDualSieve.Instances.toy_filtration_stage_two_verified`. -/
theorem toy_filtration_stage_two_verified_locked : paper_claim_toy_filtration_stage_two_verified :=
  (intended_correspondence_toy_filtration_stage_two_verified).mp @HodgeDualSieve.Instances.toy_filtration_stage_two_verified

/-- The statement of `HodgeDualSieve.Instances.toy_filtration_four_falsified`. -/
def formal_claim_toy_filtration_four_falsified : Prop :=
  ∀ n : Nat, classify (Instances.toyFiltration.system n) 4 = Verdict.falsified

/-- Two-directional correspondence between `HodgeDualSieve.Instances.toy_filtration_four_falsified` and the paper transcription. -/
theorem intended_correspondence_toy_filtration_four_falsified :
    formal_claim_toy_filtration_four_falsified ↔ paper_claim_toy_filtration_four_falsified := by
  have key : ∀ n : Nat,
      classify (Instances.toyFiltration.system n) 4 =
        (if (n = 1 ∧ (4 : Fin 6).val = 0) ∨ (2 ≤ n ∧ (4 : Fin 6).val < 3) then
          Verdict.verified
        else if (4 : Fin 6).val = 4 then Verdict.falsified else Verdict.residual) := by
    intro n
    unfold classify
    dsimp only [CertificateFiltration.system, Instances.toyFiltration]
    by_cases h1 : (n = 1 ∧ (4 : Fin 6).val = 0) ∨ (2 ≤ n ∧ (4 : Fin 6).val < 3)
    · rw [if_pos h1, if_pos h1]
    · rw [if_neg h1, if_neg h1]
      rw [if_pos (show (4 : Fin 6).val = 4 from rfl), if_pos (show (4 : Fin 6).val = 4 from rfl)]
  constructor
  · intro _ n
    rw [← key n]
    exact Instances.toy_filtration_four_falsified n
  · intro h n
    have h' := h n
    change classify (Instances.toyFiltration.system n) 4 = Verdict.falsified
    rw [key n]
    exact h'

/-- Public locked form of `HodgeDualSieve.Instances.toy_filtration_four_falsified`. -/
theorem toy_filtration_four_falsified_locked : paper_claim_toy_filtration_four_falsified :=
  (intended_correspondence_toy_filtration_four_falsified).mp @HodgeDualSieve.Instances.toy_filtration_four_falsified

end HodgeDualSieve.Semantics
