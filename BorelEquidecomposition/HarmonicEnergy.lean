module

public import BorelEquidecomposition.HarmonicLayer
public import BorelEquidecomposition.AngularEnergy
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Passing a uniform spectral gap through the degree filtration

Orthogonality splits both the variance and the energy. The constant mode
has zero variance, so a common lower bound on nonconstant layers works for
all polynomials. Both quadratic forms are continuous on the actual L² space,
where polynomials are dense by Stone–Weierstrass and regularity of the measure.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Module
open scoped ENNReal RealInnerProductSpace

namespace BorelEquidecomposition.Angular.Harmonic

/-- The same inequality on every nonconstant polynomial layer. -/
def LayerGap (Q : Finset Rot) (κ : ℝ) : Prop :=
  ∀ (n : ℕ) (f : C(Ω,ℝ)), f ∈ H n → κ^2 * pair f f ≤
    ∑ g ∈ Q, pair (f - pull g.val.val.linearIsometryEquiv f)
      (f - pull g.val.val.linearIsometryEquiv f)

def center (f : C(Ω,ℝ)) : C(Ω,ℝ) := f - pair f 1 • (1 : C(Ω,ℝ))

theorem center_mem_P {n : ℕ} {f : C(Ω,ℝ)} (h : f ∈ P n) : center f ∈ P n :=
  (P n).sub_mem h ((P n).smul_mem _ (one_mem_P _))

theorem const_of_P_zero {f : C(Ω,ℝ)} (h : f ∈ P 0) :
    ∃ r : ℝ, f = r • (1 : C(Ω,ℝ)) := by
  induction h using Submodule.span_induction with
  | mem f hf =>
    rcases hf with ⟨a,b,c,ha,rfl⟩
    refine ⟨1, ?_⟩
    simp [mono, show a = 0 by omega, show b = 0 by omega, show c = 0 by omega]
  | zero => exact ⟨0, by simp⟩
  | add _ _ _ _ h₁ h₂ =>
    obtain ⟨s,rfl⟩ := h₁
    obtain ⟨t,rfl⟩ := h₂
    exact ⟨s+t,(add_smul _ _ _).symm⟩
  | smul r _ _ h₁ =>
    obtain ⟨s,rfl⟩ := h₁
    exact ⟨r*s,smul_smul _ _ _⟩

theorem pair_one : pair 1 1 = 1 := by simp [pair_apply]

theorem center_const {f : C(Ω,ℝ)} (h : f ∈ P 0) : center f = 0 := by
  obtain ⟨r,rfl⟩ := const_of_P_zero h
  simp [center, pair_one]

theorem center_add {n : ℕ} (f : C(Ω,ℝ)) {h : C(Ω,ℝ)} (hh : h ∈ H n) :
    center (f+h) = center f + h := by
  simp only [center, map_add, LinearMap.add_apply, hh.2 _ (one_mem_P n), add_zero]
  abel

theorem pair_add_layer {n : ℕ} {f h : C(Ω,ℝ)} (hf : f ∈ P n) (hh : h ∈ H n) :
    pair (f+h) (f+h) = pair f f + pair h h := by
  have hz := hh.2 _ hf
  have hz' : pair f h = 0 := (pair_comm _ _).trans hz
  simp [hz, hz']

theorem pair_motion_add {n : ℕ} {f h : C(Ω,ℝ)} (hf : f ∈ P n) (hh : h ∈ H n)
    (q : E ≃ₗᵢ[ℝ] E) :
    pair (f+h - pull q (f+h)) (f+h - pull q (f+h)) =
      pair (f - pull q f) (f - pull q f) + pair (h - pull q h) (h - pull q h) := by
  rw [map_add, add_sub_add_comm]
  exact pair_add_layer ((P n).sub_mem hf (pull_mem_P q hf))
    ((H n).sub_mem hh (pull_mem_H q hh))

theorem LayerGap.poly {Q : Finset Rot} {κ : ℝ} (hQ : LayerGap Q κ) {n : ℕ}
    {f : C(Ω,ℝ)} (hf : f ∈ P n) :
    κ^2 * pair (center f) (center f) ≤
      ∑ g ∈ Q, pair (f - pull g.val.val.linearIsometryEquiv f)
        (f - pull g.val.val.linearIsometryEquiv f) := by
  induction n generalizing f with
  | zero =>
    rw [center_const hf, map_zero, mul_zero]
    exact Finset.sum_nonneg (fun _ _ ↦ pair_nonneg _)
  | succ n ih =>
    rw [← P_sup_H] at hf
    obtain ⟨g,hg,h,hh,rfl⟩ := Submodule.mem_sup.mp hf
    simp only [center_add g hh, pair_add_layer (center_mem_P hg) hh,
      pair_motion_add hg hh, Finset.sum_add_distrib, mul_add]
    exact add_le_add (ih hg) (hQ n h hh)

private abbrev Hil := Lp ℝ 2 (σ : Measure Ω)

private def embed : C(Ω,ℝ) →L[ℝ] Hil :=
  ContinuousMap.toLp 2 (σ : Measure Ω) ℝ

private theorem embed_ae (f : C(Ω,ℝ)) : ⇑(embed f) =ᵐ[(σ : Measure Ω)] ⇑f :=
  ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (σ : Measure Ω) f

private theorem denseHil : DenseRange (fun p : polyAlg ↦ embed p.val) := by
  have h : DenseRange (fun p : polyAlg ↦ p.val) := by
    apply Metric.denseRange_iff.mpr
    intro f ε hε
    obtain ⟨n,g,hg,h⟩ := dense_P f ε hε
    exact ⟨⟨g,n,hg⟩, by rwa [dist_comm, dist_eq_norm]⟩
  have he : DenseRange embed :=
    ContinuousMap.toLp_denseRange ℝ (σ : Measure Ω) ℝ (p := 2) (by simp)
  exact he.comp h embed.continuous

private def liftCenter (F : Hil) : Hil := F - inner ℝ F (embed 1) • embed 1

private def liftMove (g : Rot) (F : Hil) : Hil :=
  F - Lp.compMeasurePreserving _ (σ_inv g.val.val.linearIsometryEquiv) F

private def liftGap (Q : Finset Rot) (κ : ℝ) (F : Hil) : Prop :=
  κ^2 * ‖liftCenter F‖^2 ≤ ∑ g ∈ Q, ‖liftMove g F‖^2

private theorem closed_liftGap (Q : Finset Rot) (κ : ℝ) :
    IsClosed {F | liftGap Q κ F} := by
  have hc : Continuous liftCenter := by
    unfold liftCenter
    have hu : Continuous (fun _ : Hil ↦ embed 1) := continuous_const
    have h₁ : Continuous (fun F : Hil ↦ inner ℝ F (embed 1)) := continuous_id'.inner hu
    exact continuous_id'.sub (h₁.smul hu)
  have hm (g : Rot) : Continuous (liftMove g) :=
    continuous_id'.sub (Lp.isometry_compMeasurePreserving
      (σ_inv g.val.val.linearIsometryEquiv)).continuous
  exact isClosed_le (continuous_const.mul (hc.norm.pow 2))
    (continuous_finsetSum Q fun g _ ↦ (hm g).norm.pow 2)

private theorem normSq_ae {F : Hil} {f : Ω → ℝ} (hf : ⇑F =ᵐ[(σ : Measure Ω)] f) :
    ‖F‖^2 = ∫ x, (f x)^2 ∂(σ : Measure Ω) := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf] with x hx
  rw [Real.inner_apply, hx, sq]

private theorem mean_ae {F : Hil} {f : Ω → ℝ} (hf : ⇑F =ᵐ[(σ : Measure Ω)] f) :
    inner ℝ F (embed 1) = ∫ y, f y ∂(σ : Measure Ω) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf, embed_ae 1] with x hx h1
  rw [Real.inner_apply, hx, h1, ContinuousMap.one_apply, mul_one]

private theorem liftGap_iff (Q : Finset Rot) (κ : ℝ) {F : Hil} {f : Ω → ℝ}
    (hf : ⇑F =ᵐ[(σ : Measure Ω)] f) :
    liftGap Q κ F ↔
    κ^2 * (∫ x, (f x - ∫ y, f y ∂(σ : Measure Ω))^2 ∂(σ : Measure Ω)) ≤
      ∑ g ∈ Q, ∫ x, (f x - f (g • x))^2 ∂(σ : Measure Ω) := by
  have hc : ⇑(liftCenter F) =ᵐ[(σ : Measure Ω)]
      fun x ↦ f x - ∫ y, f y ∂(σ : Measure Ω) := by
    unfold liftCenter
    rw [mean_ae hf]
    filter_upwards [Lp.coeFn_sub F ((∫ y, f y ∂(σ : Measure Ω)) • embed 1),
      Lp.coeFn_smul (∫ y, f y ∂(σ : Measure Ω)) (embed 1), hf, embed_ae 1] with x hs hm hx h1
    rw [hs, Pi.sub_apply, hm, Pi.smul_apply, hx, h1, ContinuousMap.one_apply, smul_eq_mul, mul_one]
  have hm (g : Rot) :
      ‖liftMove g F‖^2 = ∫ x, (f x - f (g • x))^2 ∂(σ : Measure Ω) := by
    apply normSq_ae
    have hp := σ_inv g.val.val.linearIsometryEquiv
    unfold liftMove
    filter_upwards [Lp.coeFn_sub F (Lp.compMeasurePreserving _ hp F),
      Lp.coeFn_compMeasurePreserving F hp, hf, hp.quasiMeasurePreserving.ae_eq_comp hf]
      with x hs hu hx hfx
    rw [hs, Pi.sub_apply, hu, hx, hfx]
    rfl
  simp only [liftGap, normSq_ae hc, hm]

/-- A uniform spectral gap on the layers implies the full spherical spectral gap.
The argument is valid for any real parameter since it only uses its square. -/
theorem LayerGap.energyGap {Q : Finset Rot} {κ : ℝ} (hQ : LayerGap Q κ) :
    EnergyGap Q κ := by
  intro f _ hf
  apply (liftGap_iff Q κ hf.coeFn_toLp).mp
  refine denseHil.induction_on (p := liftGap Q κ) (hf.toLp f) (closed_liftGap Q κ) ?_
  intro p
  obtain ⟨n,hp⟩ := p.property
  apply (liftGap_iff Q κ (embed_ae p.val)).mpr
  have h := hQ.poly hp
  have hmean : pair p.val 1 = ∫ y, p.val y ∂(σ : Measure Ω) := by
    simp [pair_apply]
  simp only [center, hmean, pair_apply, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
    ContinuousMap.one_apply, smul_eq_mul, mul_one, pull_apply] at h
  simp only [sq]
  simp only [sq] at h
  exact h

end BorelEquidecomposition.Angular.Harmonic
