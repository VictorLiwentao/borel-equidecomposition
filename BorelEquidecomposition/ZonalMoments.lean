module

public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# A moment characterization of the uniform law on the unit interval centered at zero

A compactly supported probability is determined by its moments.  For the uniform
law on `[-1,1]` it is enough to check the first moment and a two-step recurrence.
-/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology

namespace BorelEquidecomposition.Angular.Zonal

private theorem poly_int {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hm : ∀ᵐ t ∂μ, t ∈ Icc (-1 : ℝ) 1) (p : Polynomial ℝ) :
    Integrable (fun t ↦ p.eval t) μ := by
  have hi : IntegrableOn (fun t ↦ p.eval t) (Icc (-1:ℝ) 1) μ :=
    p.continuous.continuousOn.integrableOn_compact isCompact_Icc
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hm] at hi

theorem moments_ext {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hm : ∀ᵐ t ∂μ, t ∈ Icc (-1 : ℝ) 1) (hn : ∀ᵐ t ∂ν, t ∈ Icc (-1 : ℝ) 1)
    (powers : ∀ n : ℕ, (∫ t, t^n ∂μ) = (∫ t, t^n ∂ν)) : μ = ν := by
  have hp : ∀ p : Polynomial ℝ, (∫ t, p.eval t ∂μ) = (∫ t, p.eval t ∂ν) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q ih ih' =>
      simp only [Polynomial.eval_add]
      rw [integral_add (poly_int hm p) (poly_int hm q),
          integral_add (poly_int hn p) (poly_int hn q), ih, ih']
    | monomial n a => simp only [Polynomial.eval_monomial, integral_const_mul, powers]
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  by_contra h
  let ε := |(∫ x, f x ∂μ) - (∫ x, f x ∂ν)| / 3
  have he : 0 < ε := div_pos (abs_pos.mpr (sub_ne_zero.mpr h)) (by norm_num)
  obtain ⟨p, hP⟩ := exists_polynomial_near_of_continuousOn (-1) 1 f
    f.continuous.continuousOn ε he
  have bound (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (hl : ∀ᵐ t ∂ρ, t ∈ Icc (-1 : ℝ) 1) :
      |(∫ t, p.eval t ∂ρ) - (∫ t, f t ∂ρ)| ≤ ε := by
    rw [← integral_sub (poly_int hl p) (f.integrable ρ), ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (integrable_const ε) ?_).trans_eq ?_
    · exact hl.mono (fun t h' ↦ by rw [Real.norm_eq_abs]; exact (hP t h').le)
    · rw [integral_const, probReal_univ, one_smul]
  have left := bound μ hm
  rw [abs_sub_comm, hp p] at left
  have both := (abs_sub_le (∫ t, f t ∂μ) (∫ t, p.eval t ∂ν)
    (∫ t, f t ∂ν)).trans (add_le_add left (bound ν hn))
  unfold ε at *
  linarith

def intervalLaw : Measure ℝ := (2:ℝ≥0∞)⁻¹ • volume.restrict (Icc (-1:ℝ) 1)

instance : IsProbabilityMeasure intervalLaw := by
  constructor
  rw [intervalLaw, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num
  exact ENNReal.inv_mul_cancel (by norm_num) (by simp)

theorem intervalLaw_ae : ∀ᵐ t ∂intervalLaw, t ∈ Icc (-1 : ℝ) 1 := by
  rw [ae_iff, intervalLaw, Measure.smul_apply, smul_eq_mul]
  rw [ae_iff.mp (ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (-1:ℝ)) (b := 1))),
    mul_zero]

theorem intervalLaw_moment (n : ℕ) : (∫ t, t^n ∂intervalLaw) =
    (1 / 2) * ((1 - (-1)^(n+1)) / ((n:ℝ)+1)) := by
  rw [intervalLaw, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    ← Measure.restrict_congr_set Ioc_ae_eq_Icc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1), integral_pow, one_pow, one_div]

theorem intervalLaw_step (n : ℕ) :
    ((n:ℝ)+3) * (∫ t, t^(n+2) ∂intervalLaw) = ((n:ℝ)+1) * (∫ t, t^n ∂intervalLaw) := by
  rw [intervalLaw_moment, intervalLaw_moment]
  have same : ((-1:ℝ)^(n+2+1)) = (-1)^(n+1) := by
    rw [show n+2+1 = n+1+2 by omega, pow_add]
    norm_num
  rw [same]
  push_cast
  field_simp
  ring

theorem law_of_recurrence {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hm : ∀ᵐ t ∂μ, t ∈ Icc (-1 : ℝ) 1) (h₁ : (∫ t, t ∂μ) = 0)
    (step : ∀ n : ℕ, ((n:ℝ)+3) * (∫ t, t^(n+2) ∂μ) = ((n:ℝ)+1) * (∫ t, t^n ∂μ)) :
    μ = intervalLaw := by
  apply moments_ext hm intervalLaw_ae
  intro n
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => rw [intervalLaw_moment]; norm_num [h₁]
  | more n ihn _ =>
    apply mul_left_cancel₀ (by positivity : (n:ℝ)+3 ≠ 0)
    rw [step, intervalLaw_step, ihn]

end BorelEquidecomposition.Angular.Zonal
