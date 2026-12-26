module

public import BorelEquidecomposition.Shell
public import BorelEquidecomposition.Zonal
public import BorelEquidecomposition.AngularLift

/-! In dimension three both analytic inputs follow from the same inequality
for probability measures on the two-sphere. No assumption about measurable
matching, Euclidean expansion, radial laws or mixing is used here. -/
@[expose] public section
noncomputable section
namespace BorelEquidecomposition.Angular
open MeasureTheory Set Function Metric Centres
open scoped ENNReal NNReal Classical

theorem radial_mixing :
    ∃ c : ℝ, 0 < c ∧ ∀ ν : ProbabilityMeasure E, (ν : Measure E) shellᶜ = 0 →
      ∀ F ⊆ shell, MeasurableSet F → c * (volume : Measure E).real F ≤
      (spread ((spread ν).map (shift • ·)) : Measure E).real F :=
  ProjectionLaw.mixing zonal

theorem three_averages (μ : ProbabilityMeasure E) :
    (avg σ (resample 0) (avg σ (resample axis) (avg σ (resample 0) μ)) : Measure E) ≪
      volume :=
  three_averages_ac (meas_resample 0) (meas_resample axis)
    (show Measurable (dist (0:E)) from (continuous_const.dist continuous_id).measurable)
    (measurableSet_singleton axis) (ProjectionLaw.avoid zonal) (ProjectionLaw.radius zonal)
    polar_null μ

/-- The same finite rotations must work for all angular distributions. -/
def SphericalTV : Prop :=
  ∃ Q : Finset Rot, Q.Nonempty ∧ ∃ κ : ℝ, 0 < κ ∧ ∀ ν : ProbabilityMeasure Ω,
    tv ν σ ≤ 2/κ^2 * ∑ g ∈ Q, tv ν (ν.map (g • ·))

theorem SphericalTV.gap (h : SphericalTV) :
    FixedGap (Direct 3) (volume : Measure E) := by
  obtain ⟨Q,hQ,κ,hk,ctrl⟩ := h
  have hn := hQ.image (around 0)
  have hc : (Q.image (around axis)).card = (Q.image (around 0)).card := by
    rw [Finset.card_image_of_injective _ (around_injective _),
        Finset.card_image_of_injective _ (around_injective _)]
  have hp := Finset.card_pos.mpr hn
  exact ⟨_,hn.mono Finset.subset_union_left,κ^2 / (3 * (Q.image (around 0)).card),by positivity,
    two_centres_gap hk hn hc
      (avg_contract σ _ (meas_resample _)) (avg_contract σ _ (meas_resample _))
      (lift_control 0 ctrl) (lift_control axis ctrl) three_averages univ⟩

theorem SphericalTV.shell_expansion (h : SphericalTV) :
    DomainExpansion (Direct 3) volume shell := by
  obtain ⟨Q,_,_,hk,ctrl⟩ := h
  exact ProjectionLaw.expands zonal hk (lift_control 0 ctrl)

theorem SphericalTV.expansion (h : SphericalTV) :
    ExpansionPrinciple (Direct 3) (volume : Measure E) :=
  h.shell_expansion.all_compact shell_compact shell_int

theorem SphericalTV.uniform (h : SphericalTV) :
    UniformConclusion (Direct 3) (volume : Measure E) :=
  Euclidean.uniform_of_inputs le_rfl h.gap h.expansion

theorem SphericalTV.three (h : SphericalTV)
    (A B : Set E) (ha : MeasurableSet A) (hb : MeasurableSet B)
    (ba : Bornology.IsBounded A) (bb : Bornology.IsBounded B)
    (oa : (interior A).Nonempty) (ob : (interior B).Nonempty)
    (eq : volume A = volume B) :
    ∃ W : Finset (Direct 3), Partition W A B :=
  Euclidean.three h.gap ⟨shell,shell_compact,shell_int,h.shell_expansion⟩
    A B ha hb ba bb oa ob eq

end BorelEquidecomposition.Angular
