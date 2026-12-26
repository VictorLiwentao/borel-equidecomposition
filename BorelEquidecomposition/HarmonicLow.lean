module

public import BorelEquidecomposition.SpinCont
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# A simultaneous gap on any finite set of low degrees

Transitivity and right invariance make the quaternion average of a translate
constant. On a nonconstant layer the average matrix coefficient against the
original vector is therefore zero. Some translate moves each nonzero vector
by more than its own L² norm. Openness and compactness allow finitely many
translates to work for every vector in the layer.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Module
open scoped ENNReal RealInnerProductSpace

namespace BorelEquidecomposition.Angular.Harmonic

private theorem orbital_average (f : C(Ω,ℝ)) (x y : Ω) :
    (∫ k, move k f y ∂(spinProb : Measure K)) =
      (∫ k, move k f x ∂(spinProb : Measure K)) := by
  obtain ⟨g,rfl⟩ := spin_transitive x y
  have h := integral_mul_right_eq_self (μ := (spinProb : Measure K))
    (fun k ↦ move k f x) g
  simpa only [move_mul, move_apply] using h

theorem average_correlation {n : ℕ} {f : C(Ω,ℝ)} (hf : f ∈ H n) :
    (∫ k, pair (move k f) f ∂(spinProb : Measure K)) = 0 := by
  obtain ⟨x⟩ := Measure.nonempty_of_neZero (σ : Measure Ω)
  have hc : Continuous (Function.uncurry (fun (k : K) (y : Ω) ↦ move k f y * f y)) :=
    (f.continuous.comp continuous_spin).mul (f.continuous.comp continuous_snd)
  have hz : (∫ y, f y ∂(σ : Measure Ω)) = 0 := by
    simpa [pair_apply] using hf.2 _ (one_mem_P n)
  let A := ∫ k, move k f x ∂(spinProb : Measure K)
  simp only [pair_apply]
  rw [integral_integral_swap (Zonal.compact_int hc)]
  calc
    _ = ∫ y, A * f y ∂(σ : Measure Ω) := by
      apply integral_congr_ae
      filter_upwards with y
      rw [integral_mul_const, orbital_average f x y]
    _ = 0 := by rw [integral_const_mul, hz, mul_zero]

private theorem exists_motion {n : ℕ} {f : C(Ω,ℝ)} (hf : f ∈ H n) (hne : f ≠ 0) :
    ∃ k : K, pair f f < pair (f - move k f) (f - move k f) := by
  have hp : 0 < pair f f := (pair_nonneg f).lt_of_ne (fun h ↦ hne (pair_self_eq_zero h.symm))
  by_contra! h
  have hle (k : K) : pair f f / 2 ≤ pair (move k f) f := by
    have h₀ := h k
    simp only [map_sub, LinearMap.sub_apply, move_pair, pair_comm f (move k f)] at h₀
    linarith
  have hi := integral_mono (μ := (spinProb : Measure K)) (integrable_const (pair f f / 2))
    (Zonal.compact_int (cont_pair_move f f)) hle
  rw [integral_const, probReal_univ, one_smul, average_correlation hf] at hi
  linarith

private theorem open_motion (n : ℕ) (k : K) :
    IsOpen {v : H n | pair v.val v.val < pair (v.val - move k v.val) (v.val - move k v.val)} := by
  let : ProperSpace (H n) := FiniteDimensional.proper ℝ _
  have hc : Continuous (fun p : H n × Ω ↦ p.1.val p.2) :=
    (continuous_subtype_val.comp continuous_fst).eval continuous_snd
  have hi (F : H n → Ω → ℝ) (hc' : Continuous (Function.uncurry F)) :
      Continuous (fun v ↦ ∫ x, F v x ∂(σ : Measure Ω)) := by
    simpa only [Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ := (σ : Measure Ω)) hc' isCompact_univ
  have hq : Continuous (fun v : H n ↦ pair v.val v.val) :=
    hi (fun v x ↦ v.val x * v.val x) (hc.mul hc)
  let D : H n →ₗ[ℝ] H n := LinearMap.id - (move k).restrict (fun _ h ↦ move_mem k h)
  exact isOpen_lt hq (hq.comp D.continuous_of_finiteDimensional)

private theorem finite_motion (n : ℕ) :
    ∃ S : Finset K, ∀ f ∈ H n, f ≠ 0 → ∃ k ∈ S,
      pair f f < pair (f - move k f) (f - move k f) := by
  let : ProperSpace (H n) := FiniteDimensional.proper ℝ _
  let U := fun k : K ↦
    {v : H n | pair v.val v.val < pair (v.val - move k v.val) (v.val - move k v.val)}
  have hu : Metric.sphere (0 : H n) 1 ⊆ ⋃ k : K, U k := by
    intro v hv
    have hv' : v.val ≠ 0 := by
      intro he
      have he' : v = 0 := Subtype.ext he
      simpa [he'] using mem_sphere_zero_iff_norm.mp hv
    exact mem_iUnion.mpr (exists_motion v.property hv')
  obtain ⟨S,hS⟩ := (isCompact_sphere (0 : H n) 1).elim_finite_subcover U (open_motion n) hu
  refine ⟨S, ?_⟩
  intro f hf hf'
  let r := ‖f‖⁻¹
  have hr : 0 < r := inv_pos.mpr (norm_pos_iff.mpr hf')
  let v : H n := ⟨r • f, (H n).smul_mem _ hf⟩
  have hv : v ∈ Metric.sphere (0 : H n) 1 := by
    apply mem_sphere_zero_iff_norm.mpr
    change ‖r • f‖ = 1
    rw [norm_smul, Real.norm_of_nonneg hr.le, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hf')]
  obtain ⟨k,hk,h⟩ := mem_iUnion₂.mp (hS hv)
  refine ⟨k,hk,?_⟩
  change pair (r • f) (r • f) <
    pair (r • f - move k (r • f)) (r • f - move k (r • f)) at h
  rw [map_smul (move k), ← smul_sub] at h
  simpa only [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_lt_mul_iff_right₀ hr] using h

theorem low_layers (N : ℕ) :
    ∃ Q : Finset Rot, ∀ n < N, ∀ f ∈ H n, (1/10000:ℝ) * pair f f ≤
      ∑ g ∈ Q, pair (f - pull g.val.val.linearIsometryEquiv f)
        (f - pull g.val.val.linearIsometryEquiv f) := by
  classical
  choose S hS using finite_motion
  let Q := ((Finset.range N).biUnion S).image spin
  refine ⟨Q, ?_⟩
  intro n hn f hf
  by_cases hf' : f = 0
  · simp [hf']
  obtain ⟨k,hk,h⟩ := hS n f hf hf'
  have hmem : spin k ∈ Q :=
    Finset.mem_image_of_mem spin (Finset.mem_biUnion.mpr ⟨n, Finset.mem_range.mpr hn, hk⟩)
  have hle : (1/10000:ℝ) * pair f f ≤ pair f f := by linarith [pair_nonneg f]
  exact (hle.trans h.le).trans (Finset.single_le_sum
    (f := fun g : Rot ↦ pair (f - pull g.val.val.linearIsometryEquiv f)
      (f - pull g.val.val.linearIsometryEquiv f)) (fun _ _ ↦ pair_nonneg _) hmem)

end BorelEquidecomposition.Angular.Harmonic
