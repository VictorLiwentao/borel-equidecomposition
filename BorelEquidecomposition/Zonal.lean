module

public import BorelEquidecomposition.SphereBase
public import BorelEquidecomposition.ZonalMoments
public import BorelEquidecomposition.ZonalDerivative
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# The height of a uniform point of the sphere

By orthogonal invariance the mean height is zero. To compute higher moments,
reflect in the plane with normal `eᵢ + t e₀` for each of the two other coordinates
`i`, and differentiate at zero. Summing the two identities eliminates the mixed
moments via the unit sphere equation. Compact moment determinacy then identifies
the height distribution.
-/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology RealInnerProductSpace InnerProductSpace

namespace BorelEquidecomposition.Angular

namespace Zonal

def coord (i : Fin 3) (x : Ω) : ℝ := x.val i

theorem cont_coord (i : Fin 3) : Continuous (coord i) :=
  (EuclideanSpace.proj i : E →L[ℝ] ℝ).continuous.comp continuous_subtype_val

theorem cont_z : Continuous z := cont_coord 0

theorem z_mem (x : Ω) : z x ∈ Icc (-1 : ℝ) 1 := by
  have h : ‖z x‖ ≤ 1 := (PiLp.norm_apply_le (x:E) 0).trans_eq (unit x)
  rw [Real.norm_eq_abs] at h
  exact abs_le.mp h

theorem sphere_eq (x : Ω) : z x^2 + coord 1 x^2 + coord 2 x^2 = 1 := by
  have h := EuclideanSpace.norm_sq_eq (x:E)
  rw [unit, one_pow, Fin.sum_univ_three] at h
  simp only [Real.norm_eq_abs, sq_abs] at h
  exact h.symm

theorem inv_integral (q : E ≃ₗᵢ[ℝ] E) {f : Ω → ℝ} (hf : Continuous f) :
    (∫ x, f (act q x) ∂(σ : Measure Ω)) = (∫ x, f x ∂(σ : Measure Ω)) := by
  rw [← integral_map (σ_inv q).measurable.aemeasurable hf.aestronglyMeasurable,
    (σ_inv q).map_eq]

theorem mean_zero : (∫ x, z x ∂(σ : Measure Ω)) = 0 := by
  have h := inv_integral (LinearIsometryEquiv.neg ℝ) cont_z
  change (∫ x, -z x ∂(σ : Measure Ω)) = _ at h
  rw [integral_neg] at h
  linarith

def normal (i : Fin 3) (t : ℝ) : E :=
  EuclideanSpace.single i 1 + EuclideanSpace.single 0 t

theorem normal_inner (i : Fin 3) (t : ℝ) (x : E) :
    inner ℝ (normal i t) x = x i + t * x 0 := by
  simp [normal, inner_add_left, EuclideanSpace.inner_single_left]

theorem normal_zero {i : Fin 3} (hi : i ≠ 0) (t : ℝ) : normal i t 0 = t := by
  simp [normal, PiLp.add_apply, EuclideanSpace.single, hi.symm]

theorem normal_i {i : Fin 3} (hi : i ≠ 0) (t : ℝ) : normal i t i = 1 := by
  simp [normal, PiLp.add_apply, EuclideanSpace.single, hi]

theorem normal_sq {i : Fin 3} (hi : i ≠ 0) (t : ℝ) : ‖normal i t‖^2 = 1 + t^2 := by
  rw [← real_inner_self_eq_norm_sq, normal_inner, normal_i hi, normal_zero hi, sq]

def refl (i : Fin 3) (t : ℝ) : E ≃ₗᵢ[ℝ] E := (ℝ ∙ normal i t)ᗮ.reflection

theorem refl_apply {i : Fin 3} (hi : i ≠ 0) (t : ℝ) (x : E) (j : Fin 3) :
    (1+t^2) * refl i t x j = (1+t^2) * x j - 2 * (x i + t*x 0) * normal i t j := by
  rw [refl, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply,
    normal_inner]
  simp only [PiLp.neg_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, two_smul,
    RCLike.ofReal_real_eq_id, id, normal_sq hi]
  have h : 0 < 1 + t^2 := by positivity
  field_simp
  ring

/-- The derivative in a coordinate plane relates a mixed moment to the pure
height moment of the same order. -/
theorem mixed {i : Fin 3} (hi : i ≠ 0) (n : ℕ) :
    ((n:ℝ)+1) * (∫ x, z x^n * coord i x^2 ∂(σ : Measure Ω)) =
      (∫ x, z x^(n+2) ∂(σ : Measure Ω)) := by
  apply mixed_moment cont_z (cont_coord i)
  intro t
  have hu (x : Ω) : U t (z x) (coord i x) = (1+t^2) * z (act (refl i t) x) := by
    change U t (x.val 0) (x.val i) = (1+t^2) * refl i t x 0
    rw [refl_apply hi, normal_zero hi, U]
    ring
  have hv (x : Ω) : V t (z x) (coord i x) = (1+t^2) * coord i (act (refl i t) x) := by
    change V t (x.val 0) (x.val i) = (1+t^2) * refl i t x i
    rw [refl_apply hi, normal_i hi, V, mul_one]
  let f : Ω → ℝ := fun x ↦ z x^(n+1) * coord i x
  have hf : Continuous f := (cont_z.pow (n+1)).mul (cont_coord i)
  calc
    _ = ∫ x, (1+t^2)^(n+2) * f (act (refl i t) x) ∂(σ : Measure Ω) := by
      apply integral_congr_ae
      filter_upwards with x
      rw [hu, hv, mul_pow, pow_succ (1+t^2) (n+1)]
      unfold f
      ring
    _ = _ := by rw [integral_const_mul, inv_integral _ hf]

theorem height_step (n : ℕ) :
    ((n:ℝ)+3) * (∫ x, z x^(n+2) ∂(σ : Measure Ω)) =
      ((n:ℝ)+1) * (∫ x, z x^n ∂(σ : Measure Ω)) := by
  have total : (∫ x, z x^n * coord 1 x^2 + z x^n * coord 2 x^2 ∂(σ : Measure Ω)) =
      (∫ x, z x^n - z x^(n+2) ∂(σ : Measure Ω)) := by
    apply integral_congr_ae
    filter_upwards with x
    conv_rhs =>
      lhs
      rw [← mul_one (z x^n), ← sphere_eq x]
    ring
  have hi (i : Fin 3) : Integrable (fun x ↦ z x^n * coord i x^2) (σ : Measure Ω) :=
    compact_int ((cont_z.pow n).mul ((cont_coord i).pow 2))
  have hj (m : ℕ) : Integrable (fun x ↦ z x^m) (σ : Measure Ω) :=
    compact_int (cont_z.pow m)
  rw [integral_add (hi 1) (hi 2), integral_sub (hj n) (hj (n+2))] at total
  have weighted := congrArg (fun a : ℝ ↦ ((n:ℝ)+1)*a) total
  rw [mul_add, mixed (i := 1) (by decide), mixed (i := 2) (by decide)] at weighted
  linarith

end Zonal

open Zonal in
/-- The first coordinate of normalized area measure on the unit two-sphere
is uniformly distributed on the interval `[-1,1]`. -/
theorem zonal : (σ : Measure Ω).map z =
    (2:ℝ≥0∞)⁻¹ • volume.restrict (Icc (-1:ℝ) 1) := by
  have hz := cont_z.measurable.aemeasurable (μ := (σ : Measure Ω))
  have : IsProbabilityMeasure ((σ : Measure Ω).map z) :=
    (Measure.isProbabilityMeasure_map_iff hz).mpr inferInstance
  apply law_of_recurrence
  · exact (ae_map_iff hz measurableSet_Icc).mpr (Eventually.of_forall z_mem)
  · rw [integral_map (f := fun t ↦ t) hz continuous_id'.aestronglyMeasurable]
    exact mean_zero
  · intro n
    rw [integral_map (f := fun t ↦ t^(n+2)) hz (continuous_id'.pow (n+2)).aestronglyMeasurable,
      integral_map (f := fun t ↦ t^n) hz (continuous_id'.pow n).aestronglyMeasurable]
    exact height_step n

end BorelEquidecomposition.Angular
