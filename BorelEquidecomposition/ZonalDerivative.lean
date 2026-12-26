module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Differentiating a mixed moment

In the coordinate plane of `p,q`, reflect in the line with normal `(t,1)` and
multiply both coordinates by `1 + t²`. The resulting functions `U,V` are polynomial.
The extra scaling has zero derivative at zero. Differentiating the integral
of `U^(n+1) V` therefore gives a simple mixed-moment relation whenever the
underlying law is invariant under these reflections.
-/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology

namespace BorelEquidecomposition.Angular.Zonal

def U (t p q : ℝ) : ℝ := (1 + t^2) * p - 2*t * (q + t*p)
def V (t p q : ℝ) : ℝ := (1 + t^2) * q - 2 * (q + t*p)

private def dU (t p q : ℝ) : ℝ := 2*t*p - (2 * (q+t*p) + 2*t*p)
private def dV (t p q : ℝ) : ℝ := 2*t*q - 2*p

private theorem deriv_U (t p q : ℝ) : HasDerivAt (fun s ↦ U s p q) (dU t p q) t := by
  have idt := hasDerivAt_id' t
  have h := (((hasDerivAt_const t (1:ℝ)).fun_add (idt.fun_pow 2)).mul_const p).fun_sub
    ((idt.const_mul 2).fun_mul ((hasDerivAt_const t q).fun_add (idt.mul_const p)))
  simpa [U, dU] using h

private theorem deriv_V (t p q : ℝ) : HasDerivAt (fun s ↦ V s p q) (dV t p q) t := by
  have idt := hasDerivAt_id' t
  have h := (((hasDerivAt_const t (1:ℝ)).fun_add (idt.fun_pow 2)).mul_const q).fun_sub
    (((hasDerivAt_const t q).fun_add (idt.mul_const p)).const_mul 2)
  simpa [V, dV] using h

private def dMixed (n : ℕ) (t p q : ℝ) : ℝ :=
  ((n:ℝ)+1) * U t p q ^ n * dU t p q * V t p q + U t p q ^ (n+1) * dV t p q

private theorem deriv_mixed (n : ℕ) (t p q : ℝ) :
    HasDerivAt (fun s ↦ U s p q ^ (n+1) * V s p q) (dMixed n t p q) t := by
  simpa only [dMixed, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel] using
    ((deriv_U t p q).fun_pow (n+1)).fun_mul (deriv_V t p q)

private theorem dMixed_zero (n : ℕ) (p q : ℝ) :
    dMixed n 0 p q = (2*((n:ℝ)+1)) * (p^n * q^2) - 2 * p^(n+2) := by
  simp only [dMixed, U, V, dU, dV, pow_succ]
  ring

private theorem deriv_scale (n : ℕ) (c : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1+t^2)^(n+2)*c) 0 0 := by
  have h := (((hasDerivAt_const (0:ℝ) (1:ℝ)).fun_add
    ((hasDerivAt_id' 0).fun_pow 2)).fun_pow (n+2)).mul_const c
  simpa using h

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

theorem compact_int {f : X → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem integral_deriv_zero {F F' : ℝ → X → ℝ}
    (contF : ∀ t, Continuous (F t))
    (contF' : Continuous (fun w : ℝ × X ↦ F' w.1 w.2))
    (hd : ∀ (t : ℝ) (x : X), HasDerivAt (fun s ↦ F s x) (F' t x) t)
    (h : HasDerivAt (fun t ↦ ∫ x, F t x ∂μ) 0 0) :
    (∫ x, F' 0 x ∂μ) = 0 := by
  have contF'₀ : Continuous (F' 0) := by
    have aux : Continuous (fun x : X ↦ ((0 : ℝ), x)) := continuous_const.prodMk continuous_id
    exact contF'.comp aux
  have compact : IsCompact (Icc (-1:ℝ) 1 ×ˢ (univ : Set X)) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨C,hC⟩ := compact.exists_bound_of_continuousOn contF'.continuousOn
  have diff := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := F) (F' := F') (bound := fun _ ↦ C)
    (Icc_mem_nhds (by norm_num : (-1:ℝ) < 0) (by norm_num : (0:ℝ) < 1))
    (Eventually.of_forall fun t ↦ (contF t).aestronglyMeasurable)
    (compact_int (contF 0)) contF'₀.aestronglyMeasurable
    (Eventually.of_forall fun x t ht ↦ hC (t,x) ⟨ht,mem_univ x⟩)
    (integrable_const C) (Eventually.of_forall fun x t _ ↦ hd t x)).2
  exact diff.unique h

/-- Extract the mixed-moment relation from the integral identity for the scaled
reflections. Compactness supplies one integrable bound for the whole family of
derivatives with parameter in a compact neighborhood of zero. -/
theorem mixed_moment {p q : X → ℝ} (hp : Continuous p) (hq : Continuous q) (n : ℕ)
    (h : ∀ t : ℝ, (∫ x, U t (p x) (q x) ^ (n+1) * V t (p x) (q x) ∂μ) =
      (1+t^2)^(n+2) * (∫ x, p x^(n+1) * q x ∂μ)) :
    ((n:ℝ)+1) * (∫ x, p x^n * q x^2 ∂μ) = (∫ x, p x^(n+2) ∂μ) := by
  let F : ℝ → X → ℝ := fun t x ↦ U t (p x) (q x) ^ (n+1) * V t (p x) (q x)
  let F' : ℝ → X → ℝ := fun t x ↦ dMixed n t (p x) (q x)
  have contF (t : ℝ) : Continuous (F t) := by unfold F U V; fun_prop
  have contF' : Continuous (fun w : ℝ × X ↦ F' w.1 w.2) := by
    unfold F' dMixed dU dV U V
    fun_prop
  have he : (∫ x, F' 0 x ∂μ) = 0 :=
    integral_deriv_zero (F := F) (F' := F') contF contF'
      (fun t x ↦ deriv_mixed n t (p x) (q x))
      ((deriv_scale n (∫ x, p x^(n+1) * q x ∂μ)).congr_of_eventuallyEq (Eventually.of_forall h))
  have h₁ : Integrable (fun x ↦ (2*((n:ℝ)+1)) * (p x^n * q x^2)) μ :=
    compact_int (by fun_prop)
  have h₂ : Integrable (fun x ↦ 2 * p x^(n+2)) μ := compact_int (by fun_prop)
  simp only [F', dMixed_zero] at he
  rw [integral_sub h₁ h₂, integral_const_mul, integral_const_mul] at he
  linarith

end BorelEquidecomposition.Angular.Zonal
