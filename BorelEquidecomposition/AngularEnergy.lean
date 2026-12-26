module

public import BorelEquidecomposition.SphereBase
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.Ring

/-!
# From the spherical spectral gap to expansion of measurable events

Testing the Poincaré inequality with an indicator yields the variance
`σ(S) (1 - σ(S))`. Each term of its Dirichlet energy counts both ways in
which membership can change under a rotation.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory

namespace BorelEquidecomposition.Angular

/-- Spectral gap in the squared, unnormalized Dirichlet energy convention. -/
def EnergyGap (Q : Finset Rot) (κ : ℝ) : Prop :=
  ∀ f : Ω → ℝ, Measurable f → MemLp f 2 (σ : Measure Ω) →
    κ^2 * (∫ x, (f x - ∫ y, f y ∂(σ : Measure Ω))^2 ∂(σ : Measure Ω)) ≤
      ∑ g ∈ Q, ∫ x, (f x - f (g • x))^2 ∂(σ : Measure Ω)

namespace EnergyGap

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {S : Set X}

theorem variance_indicator (hs : MeasurableSet S) :
    (∫ x, (S.indicator (fun _ ↦ (1:ℝ)) x -
      ∫ y, S.indicator (fun _ ↦ (1:ℝ)) y ∂μ)^2 ∂μ) =
    μ.real S * (1 - μ.real S) := by
  rw [integral_indicator_const _ hs, smul_eq_mul, mul_one]
  let p := μ.real S
  calc
    _ = ∫ x, S.indicator (fun _ ↦ 1-2*p) x + p^2 ∂μ := by
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx : x ∈ S
      · simp only [indicator_of_mem hx, p]
        ring
      · simp only [indicator_of_notMem hx, p]
        ring
    _ = _ := by
      rw [integral_add ((integrable_const _).indicator hs) (integrable_const _),
        integral_indicator_const _ hs, smul_eq_mul, integral_const, probReal_univ, one_smul]
      unfold p
      ring

theorem movement_indicator (hs : MeasurableSet S) {T : X → X} (ht : Measurable T) :
    (∫ x, (S.indicator (fun _ ↦ (1:ℝ)) x - S.indicator (fun _ ↦ (1:ℝ)) (T x))^2 ∂μ) =
      μ.real (S \ T ⁻¹' S) + μ.real (T ⁻¹' S \ S) := by
  have ha := hs.diff (ht hs)
  have hb := (ht hs).diff hs
  calc
    _ = ∫ x, (S \ T ⁻¹' S).indicator (fun _ ↦ (1:ℝ)) x +
        (T ⁻¹' S \ S).indicator (fun _ ↦ (1:ℝ)) x ∂μ := by
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx : x ∈ S <;> by_cases hy : T x ∈ S <;>
        simp [Set.indicator, hx, hy]
    _ = _ := by
      rw [integral_add ((integrable_const _).indicator ha) ((integrable_const _).indicator hb),
        integral_indicator_const _ ha, integral_indicator_const _ hb]
      simp

/-- An event and its complement force a quantitative number of crossings. -/
theorem indicator {Q : Finset Rot} {κ : ℝ} (h : EnergyGap Q κ) :
    ∀ S : Set Ω, MeasurableSet S →
      κ^2 * (σ : Measure Ω).real S * (1 - (σ : Measure Ω).real S) ≤
        ∑ g ∈ Q, ((σ : Measure Ω).real (S \ (g • ·) ⁻¹' S) +
          (σ : Measure Ω).real ((g • ·) ⁻¹' S \ S)) := by
  intro S hs
  have he := h (S.indicator (fun _ ↦ (1:ℝ))) (measurable_const.indicator hs)
    ((memLp_const _).indicator hs.nullMeasurableSet)
  rw [variance_indicator hs, ← mul_assoc] at he
  refine he.trans_eq (Finset.sum_congr rfl ?_)
  intro g _
  exact movement_indicator hs (measurable_const_smul g)

end EnergyGap
end BorelEquidecomposition.Angular
