module

public import BorelEquidecomposition.HarmonicBase
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Orthogonal polynomial layers

The pairing on continuous functions is positive definite because the spherical
measure has full support. Finite-dimensional duality on each degree space
then gives an algebraic orthogonal splitting with no completeness assumptions.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Module
open scoped ENNReal RealInnerProductSpace

namespace BorelEquidecomposition.Angular.Harmonic

instance σ_full : (σ : Measure Ω).IsOpenPosMeasure := by
  change Measure.IsOpenPosMeasure (((volume : Measure E).toSphere univ)⁻¹ •
    (volume : Measure E).toSphere)
  exact Measure.isOpenPosMeasure_smul _ (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))

theorem int_mul (f g : C(Ω,ℝ)) :
    Integrable (fun x ↦ f x * g x) (σ : Measure Ω) :=
  Zonal.compact_int (f.continuous.mul g.continuous)

def pair : C(Ω,ℝ) →ₗ[ℝ] C(Ω,ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun f g : C(Ω,ℝ) ↦ ∫ x, f x * g x ∂(σ : Measure Ω))
    (by
      intro f g h
      simp only [ContinuousMap.add_apply, add_mul]
      rw [integral_add (int_mul f h) (int_mul g h)])
    (by
      intro c f g
      simp only [ContinuousMap.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul])
    (by
      intro f g h
      simp only [ContinuousMap.add_apply, mul_add]
      rw [integral_add (int_mul f g) (int_mul f h)])
    (by
      intro c f g
      simp only [ContinuousMap.smul_apply, smul_eq_mul, mul_left_comm (f _) c, integral_const_mul])

theorem pair_apply (f g : C(Ω,ℝ)) : pair f g = ∫ x, f x * g x ∂(σ : Measure Ω) := rfl

theorem pair_comm (f g : C(Ω,ℝ)) : pair f g = pair g f := by
  simp only [pair_apply, mul_comm]

theorem pair_nonneg (f : C(Ω,ℝ)) : 0 ≤ pair f f :=
  integral_nonneg fun x ↦ mul_self_nonneg (f x)

theorem pair_self_eq_zero {f : C(Ω,ℝ)} (h : pair f f = 0) : f = 0 := by
  have ha := (integral_eq_zero_iff_of_nonneg (fun x ↦ mul_self_nonneg (f x))
    (int_mul f f)).mp h
  have hb : (fun x ↦ f x * f x) = (fun _ ↦ (0:ℝ)) :=
    ((f.continuous.mul f.continuous).ae_eq_iff_eq (σ : Measure Ω) continuous_const).mp ha
  ext x
  exact mul_self_eq_zero.mp (congrFun hb x)

theorem pair_pull (q : E ≃ₗᵢ[ℝ] E) (f g : C(Ω,ℝ)) : pair (pull q f) (pull q g) = pair f g :=
  Zonal.inv_integral q (f.continuous.mul g.continuous)

theorem pair_pull_left (q : E ≃ₗᵢ[ℝ] E) (f g : C(Ω,ℝ)) :
    pair (pull q f) g = pair f (pull q.symm g) := by
  have eq : pull q (pull q.symm g) = g := by
    ext x
    have eq' : act q.symm (act q x) = x := Subtype.ext (q.symm_apply_apply _)
    rw [pull_apply, pull_apply, eq']
  exact (congrArg (pair (pull q f)) eq.symm).trans (pair_pull q f _)

/-- The degree `n+1` layer, viewed inside the space of continuous functions. -/
def H (n : ℕ) : Submodule ℝ C(Ω,ℝ) where
  carrier := {f | f ∈ P (n+1) ∧ ∀ g ∈ P n, pair f g = 0}
  zero_mem' := ⟨(P _).zero_mem, by simp⟩
  add_mem' := by
    rintro f g ⟨hf,h⟩ ⟨hg,h'⟩
    exact ⟨(P _).add_mem hf hg, fun k hk ↦ by simp [h k hk, h' k hk]⟩
  smul_mem' := by
    rintro c f ⟨hf,h⟩
    exact ⟨(P _).smul_mem c hf, fun k hk ↦ by simp [h k hk]⟩

theorem mem_H {n : ℕ} {f : C(Ω,ℝ)} :
    f ∈ H n ↔ f ∈ P (n+1) ∧ ∀ g ∈ P n, pair f g = 0 := Iff.rfl

theorem H_le_P (n : ℕ) : H n ≤ P (n+1) := fun _ h ↦ h.1

instance H_finite (n : ℕ) : FiniteDimensional ℝ (H n) :=
  Module.Finite.of_injective (Submodule.inclusion (H_le_P n))
    (Submodule.inclusion_injective _)

theorem pull_mem_H (q : E ≃ₗᵢ[ℝ] E) {n : ℕ} {f : C(Ω,ℝ)} (hf : f ∈ H n) :
    pull q f ∈ H n :=
  ⟨pull_mem_P q hf.1, fun g hg ↦ (pair_pull_left q f g).trans (hf.2 _ (pull_mem_P q.symm hg))⟩

theorem P_disjoint_H (n : ℕ) : Disjoint (P n) (H n) :=
  Submodule.disjoint_def.mpr fun _ hp hh ↦ pair_self_eq_zero (hh.2 _ hp)

private def toDual (n : ℕ) : C(Ω,ℝ) →ₗ[ℝ] Module.Dual ℝ (P n) where
  toFun f := (pair f).domRestrict (P n)
  map_add' f g := by ext x; simp
  map_smul' c f := by ext x; simp

/-- Subtract the unique polynomial in the lower degree space representing the
same functional on that space. -/
theorem P_sup_H (n : ℕ) : P n ⊔ H n = P (n+1) := by
  refine le_antisymm (sup_le (P_mono (Nat.le_succ n)) (H_le_P n)) ?_
  let T := (toDual n).domRestrict (P n)
  have hi : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    exact Subtype.ext (pair_self_eq_zero (LinearMap.congr_fun hf f))
  have hs : Function.Surjective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).mp hi
  intro f hf
  obtain ⟨g,hg⟩ := hs (toDual n f)
  refine Submodule.mem_sup.mpr ⟨g, g.property, f - g.val, ⟨(P _).sub_mem hf
    (P_mono (Nat.le_succ n) g.property), ?_⟩, by abel⟩
  intro h hh
  have eq : pair g.val h = pair f h := LinearMap.congr_fun hg ⟨h,hh⟩
  rw [map_sub, LinearMap.sub_apply, eq, sub_self]

theorem finrank_P_succ (n : ℕ) :
    finrank ℝ (P (n+1)) = finrank ℝ (P n) + finrank ℝ (H n) := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (P n) (H n)
  rw [P_sup_H, (P_disjoint_H n).eq_bot, finrank_bot, add_zero] at h
  exact h

end BorelEquidecomposition.Angular.Harmonic
