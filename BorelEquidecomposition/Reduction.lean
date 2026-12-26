module

public import BorelEquidecomposition.Scale
public import BorelEquidecomposition.Euclidean
public import BorelEquidecomposition.Matching

/-! Both analytic inputs are visible parameters. The matching step is proved in Matching.lean.
A proof of an implication here does not prove its hypotheses. -/
@[expose] public section

open MeasureTheory Set Metric
open scoped Pointwise
namespace BorelEquidecomposition
namespace Euclidean

variable {d : ℕ}

/-- Theorem B for direct Euclidean motions, conditional on the stated inputs. -/
theorem uniform_of_inputs (hd : 3 ≤ d)
    (hg : FixedGap (Direct d) (volume : Measure (Rn d)))
    (he : ExpansionPrinciple (Direct d) (volume : Measure (Rn d))) :
    UniformConclusion (Direct d) (volume : Measure (Rn d)) := by
  have : NeZero d := ⟨by omega⟩
  exact BorelEquidecomposition.uniform_of_inputs isometry_coincidence_empty he (matchingPrinciple _ _)
    (absorption_of_smallGap (hg.small conjugate_dilation))

/-- Theorem A with arbitrary Borel target. -/
theorem classification_of_inputs (hd : 3 ≤ d)
    (hg : FixedGap (Direct d) (volume : Measure (Rn d)))
    (he : ExpansionPrinciple (Direct d) (volume : Measure (Rn d)))
    {A B : Set (Rn d)} (ha : MeasurableSet A) (hb : MeasurableSet B)
    (da : Domain (Direct d) A) :
    (∃ W : Finset (Direct d), Partition W A B) ↔
      Domain (Direct d) B ∧ volume A = volume B :=
  classification_of_uniform (uniform_of_inputs hd hg he) da ha hb

/-- Theorem 1.1 with the order of the uniform quantifiers explicit. -/
theorem euclidean_of_inputs (hd : 3 ≤ d)
    (hg : FixedGap (Direct d) (volume : Measure (Rn d)))
    (he : ExpansionPrinciple (Direct d) (volume : Measure (Rn d))) :
    (∀ A B : Set (Rn d), MeasurableSet A → MeasurableSet B →
      Bornology.IsBounded A → Bornology.IsBounded B →
      (interior A).Nonempty → (interior B).Nonempty → volume A = volume B →
      ∃ W : Finset (Direct d), Partition W A B) ∧
    (∀ R ρ : ℝ, 0 < ρ → ∃ W : Finset (Direct d), ∀ A B : Set (Rn d),
      MeasurableSet A → MeasurableSet B →
      A ⊆ closedBall 0 R → B ⊆ closedBall 0 R →
      (∃ a, ball a ρ ⊆ A) → (∃ b, ball b ρ ⊆ B) →
      volume A = volume B → Partition W A B) := by
  constructor
  · intro A B ha hb a b oa ob eq
    exact (classification_of_inputs hd hg he ha hb
      (domain_of_interior _ a.isCompact_closure oa)).mpr
        ⟨domain_of_interior _ b.isCompact_closure ob,eq⟩
  · intro R ρ hρ
    let r := max 1 R
    have hr : 0 < r := lt_of_lt_of_le one_pos (le_max_left _ _)
    obtain ⟨W,hw⟩ := uniformBalls_of_uniform (uniform_of_inputs hd hg he)
      (closedBall 0 r) ρ (isCompact_closedBall _ _)
      ((nonempty_ball.mpr hr).mono (interior_maximal ball_subset_closedBall isOpen_ball)) hρ
    have inc : closedBall (0:Rn d) R ⊆ closedBall 0 r :=
      closedBall_subset_closedBall (le_max_right ..)
    exact ⟨W,fun A B ha hb ap bp => hw A B ha hb (ap.trans inc) (bp.trans inc)⟩

end Euclidean
end BorelEquidecomposition
