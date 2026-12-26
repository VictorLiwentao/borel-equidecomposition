module

public import BorelEquidecomposition.SpectralGap
public import BorelEquidecomposition.CubeExpansion
public import BorelEquidecomposition.ProductGap

/-!
# Borel equidecomposition in every Euclidean dimension at least three

Both analytic statements hold in dimension three. The step from d to d+1
uses motions that fix the first coordinate, and a quarter turn in the
plane of the first two coordinates. The two induction steps are independent.
-/
@[expose] public section
open MeasureTheory Set Metric
namespace BorelEquidecomposition.Euclidean

variable {d : ℕ}

theorem singular_gap (hd : 3 ≤ d) : FixedGap (Direct d) (volume : Measure (Rn d)) := by
  induction d, hd using Nat.le_induction with
  | base => exact displacement_gap
  | succ d hd ih =>
    have : NeZero d := ⟨by omega⟩
    exact gap_succ d ih

theorem compact_expansion (hd : 3 ≤ d) :
    ExpansionPrinciple (Direct d) (volume : Measure (Rn d)) := by
  induction d, hd using Nat.le_induction with
  | base => exact expansion_three
  | succ d hd ih =>
    have : NeZero d := ⟨by omega⟩
    exact expansion_succ d ih

theorem absorption (hd : 3 ≤ d) :
    AbsorptionPrinciple (Direct d) (volume : Measure (Rn d)) := by
  have : NeZero d := ⟨by omega⟩
  exact absorption_of_smallGap ((singular_gap hd).small conjugate_dilation)

/-- Theorem B for direct motions of Euclidean space. -/
theorem uniform (hd : 3 ≤ d) : UniformConclusion (Direct d) (volume : Measure (Rn d)) :=
  uniform_of_inputs hd (singular_gap hd) (compact_expansion hd)

/-- Theorem A for direct motions of Euclidean space. -/
theorem classification (hd : 3 ≤ d) {A B : Set (Rn d)}
    (ha : MeasurableSet A) (hb : MeasurableSet B) (da : Domain (Direct d) A) :
    (∃ W : Finset (Direct d), Partition W A B) ↔
      Domain (Direct d) B ∧ volume A = volume B :=
  classification_of_inputs hd (singular_gap hd) (compact_expansion hd) ha hb da

/-- Theorem 1.1, including the common finite list for fixed inner and outer radii. -/
theorem equidecomposition (hd : 3 ≤ d) :
    (∀ A B : Set (Rn d), MeasurableSet A → MeasurableSet B →
      Bornology.IsBounded A → Bornology.IsBounded B →
      (interior A).Nonempty → (interior B).Nonempty → volume A = volume B →
      ∃ W : Finset (Direct d), Partition W A B) ∧
    (∀ R ρ : ℝ, 0 < ρ → ∃ W : Finset (Direct d), ∀ A B : Set (Rn d),
      MeasurableSet A → MeasurableSet B →
      A ⊆ closedBall 0 R → B ⊆ closedBall 0 R →
      (∃ a, ball a ρ ⊆ A) → (∃ b, ball b ρ ⊆ B) →
      volume A = volume B → Partition W A B) :=
  euclidean_of_inputs hd (singular_gap hd) (compact_expansion hd)

end BorelEquidecomposition.Euclidean
