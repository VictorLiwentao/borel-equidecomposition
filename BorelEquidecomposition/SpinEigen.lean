module

public import BorelEquidecomposition.Action
public import BorelEquidecomposition.FreeShell
public import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Quaternion averaging on a harmonic layer

The six generators are closed under inversion. This makes the sum of
their pullbacks symmetric for the spherical inner product. The finite
dimensional spectral theorem is applied using only this inner product.
-/

@[expose] public section
noncomputable section
open Module
open scoped RealInnerProductSpace
namespace BorelEquidecomposition.Angular.Harmonic

open Free

private theorem spectral_core {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (p : InnerProductSpace.Core ℝ V)
    (T : V →ₗ[ℝ] V) (h : ∀ x y : V, p.inner (T x) y = p.inner x (T y)) :
    ∃ (b : Fin (finrank ℝ V) → V) (t : Fin (finrank ℝ V) → ℝ),
      (∀ i j, p.inner (b i) (b j) = if i = j then 1 else 0) ∧
      (∀ f, f = ∑ i, p.inner f (b i) • b i) ∧
      ∀ i, T (b i) = (6*t i) • b i := by
  let _ : InnerProductSpace.Core ℝ V := p
  let _ : NormedAddCommGroup V := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  let _ : InnerProductSpace ℝ V := InnerProductSpace.ofCore _
  have hs : T.IsSymmetric := h
  let b := hs.eigenvectorBasis rfl
  refine ⟨b, fun i => hs.eigenvalues rfl i / 6, fun i j => b.inner_eq_ite i j, ?_, ?_⟩
  · intro x
    have hb := b.sum_repr x
    simp only [OrthonormalBasis.repr_apply_apply, real_inner_comm x] at hb
    exact hb.symm
  · intro i
    rw [mul_div_cancel₀ _ (show (6 : ℝ) ≠ 0 by norm_num)]
    exact hs.apply_eigenvectorBasis rfl i

@[instance_reducible] private def layerCore (n : ℕ) : InnerProductSpace.Core ℝ (H n) where
  inner f h := pair f.val h.val
  conj_inner_symm f h := by simpa using pair_comm h.val f.val
  re_inner_nonneg f := pair_nonneg f.val
  add_left f h u := by simp
  smul_left f h r := by simp
  definite _ h := Subtype.ext (pair_self_eq_zero h)

def shellOp (n : ℕ) : H n →ₗ[ℝ] H n :=
  (∑ s ∈ shell 1, (move s).comp (H n).subtype).codRestrict (H n)
    (fun f => by
      simp only [LinearMap.sum_apply, LinearMap.comp_apply, Submodule.subtype_apply]
      exact Submodule.sum_mem _ fun s _ => move_mem s f.property)

lemma shellOp_apply {n : ℕ} (f : H n) :
    (shellOp n f).val = ∑ s ∈ shell 1, move s f.val := by
  simp [shellOp, LinearMap.sum_apply]

lemma shell_pair (f h : C(Ω,ℝ)) :
    pair (∑ s ∈ shell 1, move s f) h = pair f (∑ s ∈ shell 1, move s h) := by
  simp only [map_sum, LinearMap.sum_apply]
  exact Finset.sum_equiv (Equiv.inv K) (fun s => (shell_one_inv s).symm)
    (fun s _ => move_adj s f h)

theorem eigenframe (n : ℕ) :
    ∃ (b : Frame n (finrank ℝ (H n))) (t : Fin (finrank ℝ (H n)) → ℝ),
    ∀ i, ∑ s ∈ shell 1, move s (b.v i) = (6*t i) • b.v i := by
  have hs (x y : H n) :
      (layerCore n).inner (shellOp n x) y = (layerCore n).inner x (shellOp n y) := by
    change pair (shellOp n x).val y.val = pair x.val (shellOp n y).val
    rw [shellOp_apply, shellOp_apply, shell_pair]
  obtain ⟨b, t, ho, ht, he⟩ := spectral_core (layerCore n) (shellOp n) hs
  refine ⟨⟨fun i => (b i).val, fun i => (b i).property, ho, ?_⟩, t, ?_⟩
  · intro f hf
    have e := congrArg (H n).subtype (ht ⟨f,hf⟩)
    rw [map_sum] at e
    simp only [map_smul] at e
    exact e
  · intro i
    have e := congrArg Subtype.val (he i)
    rw [shellOp_apply] at e
    exact e

theorem eigen_shell_lower {f : C(Ω,ℝ)} {t : ℝ}
    (hf : pair f f = 1) (he : ∑ s ∈ shell 1, move s f = (6*t) • f)
    (ht : 0.99 ≤ t) (m : ℕ) :
    (shell m).card * (0.98 : ℝ)^m ≤ ∑ x ∈ shell m, pair (move x f) f := by
  refine shell_lower (fun x => pair (move x f) f) ht (by simpa using hf) ?_ m
  intro x
  simp only [move_mul]
  have e := congrArg (fun u => pair (move x u) f) he
  simpa [map_sum, LinearMap.sum_apply] using e

end BorelEquidecomposition.Angular.Harmonic
