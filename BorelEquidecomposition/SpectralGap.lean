module

public import BorelEquidecomposition.TraceEvent
public import BorelEquidecomposition.Three

/-!
# Exact Borel equidecomposition in three dimensions

The two inputs to the abstract Euclidean argument are theorems here.
The finite set in the uniform statement is chosen before the two sets
and before the locations of their interior balls.
-/
@[expose] public section
open MeasureTheory Set Metric
namespace BorelEquidecomposition

theorem Angular.sphere_gap : Angular.SphereGap := by
  classical
  obtain ⟨Q,hQ⟩ := Angular.Harmonic.energy_gap
  refine ⟨insert 1 Q, Finset.insert_nonempty _ _, 1/100, by norm_num, ?_⟩
  intro f hf h₂
  exact (hQ f hf h₂).trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_insert _ _) (fun _ _ _ => integral_nonneg fun _ => sq_nonneg _))

namespace Euclidean

theorem displacement_gap : FixedGap (Direct 3) (volume : Measure (Rn 3)) :=
  Angular.sphere_gap.gap

theorem expanding_shell : DomainExpansion (Direct 3) volume Angular.shell :=
  Angular.sphere_gap.shell_expansion

theorem expansion_three : ExpansionPrinciple (Direct 3) (volume : Measure (Rn 3)) :=
  Angular.sphere_gap.tv.expansion

theorem uniform_three : UniformConclusion (Direct 3) (volume : Measure (Rn 3)) :=
  Angular.sphere_gap.uniform

theorem classification_three {A B : Set (Rn 3)}
    (ha : MeasurableSet A) (hb : MeasurableSet B) (da : Domain (Direct 3) A) :
    (∃ W : Finset (Direct 3), Partition W A B) ↔
      Domain (Direct 3) B ∧ volume A = volume B :=
  Angular.sphere_gap.classification ha hb da

/-- For each outer radius and inner radius there is one finite list of motions. -/
theorem uniform_borel_equidecomposition (R ρ : ℝ) (hρ : 0 < ρ) :
    ∃ W : Finset (Direct 3), ∀ A B : Set (Rn 3), MeasurableSet A → MeasurableSet B →
      A ⊆ closedBall 0 R → B ⊆ closedBall 0 R →
      (∃ a, ball a ρ ⊆ A) → (∃ b, ball b ρ ⊆ B) →
      volume A = volume B → Partition W A B :=
  (euclidean_of_inputs le_rfl displacement_gap expansion_three).2 R ρ hρ

/-- Equal-volume bounded Borel sets with nonempty interiors in real three-space
admit a finite exact equidecomposition by orientation-preserving isometries. -/
theorem borel_equidecomposition (A B : Set (Rn 3))
    (ha : MeasurableSet A) (hb : MeasurableSet B)
    (ba : Bornology.IsBounded A) (bb : Bornology.IsBounded B)
    (oa : (interior A).Nonempty) (ob : (interior B).Nonempty)
    (eq : volume A = volume B) :
    ∃ W : Finset (Direct 3), Partition W A B :=
  Angular.sphere_gap.three A B ha hb ba bb oa ob eq

end Euclidean
end BorelEquidecomposition
