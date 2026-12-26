module

public import BorelEquidecomposition.SphereBase
public import Mathlib.Analysis.Quaternion
public import Mathlib.Analysis.Normed.Field.UnitBall
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Unit quaternions and their spherical probability
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Metric
open scoped ENNReal Pointwise

namespace BorelEquidecomposition.Angular

instance : MeasurableSpace (Quaternion ℝ) := borel _
instance : BorelSpace (Quaternion ℝ) := ⟨rfl⟩

/-- The unit quaternions, with their usual multiplicative group structure. -/
abbrev K := ↥(sphere (0 : Quaternion ℝ) 1)

@[simp] theorem norm_K (g : K) : ‖g.val‖ = 1 := mem_sphere_zero_iff_norm.mp g.property

@[simp] theorem normSq_K (g : K) : Quaternion.normSq g.val = 1 := by
  rw [Quaternion.normSq_eq_norm_mul_self, norm_K, one_mul]

theorem spin_re_sq (g : K) : g.val.re^2 ≤ 1 := by
  have h := normSq_K g
  rw [Quaternion.normSq_def'] at h
  linarith [sq_nonneg g.val.imI,sq_nonneg g.val.imJ,sq_nonneg g.val.imK]

theorem norm_spin_plane (u : K) (hu : u.val.re = 0) (t s : ℝ) :
    ‖t • (1 : Quaternion ℝ) + s • u.val‖^2 = t^2 + s^2 := by
  rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  have h := normSq_K u
  rw [Quaternion.normSq_def', hu] at h
  simp [hu]
  linear_combination s^2 * h

theorem exists_spin_plane (g : K) : ∃ u : K, u.val.re = 0 ∧
    g.val = g.val.re • (1 : Quaternion ℝ) + Real.sqrt (1 - g.val.re^2) • u.val := by
  let p := g.val.im
  have he : g.val = g.val.re • (1 : Quaternion ℝ) + p := by
    ext <;> simp [p]
  have hs : Real.sqrt (1 - g.val.re^2) = ‖p‖ := by
    have e : 1 - g.val.re^2 = ‖p‖^2 := by
      have h := normSq_K g
      rw [Quaternion.normSq_def'] at h
      rw [sq ‖p‖, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
      simp [p]
      linarith
    rw [e, Real.sqrt_sq (norm_nonneg _)]
  rw [hs]
  by_cases hp : p = 0
  · have hi : ‖(⟨0,1,0,0⟩ : Quaternion ℝ)‖ = 1 := by
      have : ‖(⟨0,1,0,0⟩ : Quaternion ℝ)‖^2 = 1 := by
        rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
        norm_num
      nlinarith [norm_nonneg (⟨0,1,0,0⟩ : Quaternion ℝ)]
    refine ⟨⟨_,mem_sphere_zero_iff_norm.mpr hi⟩, rfl, ?_⟩
    simpa only [hp,norm_zero,zero_smul] using he
  · have hu : ‖‖p‖⁻¹ • p‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp)]
    refine ⟨⟨_,mem_sphere_zero_iff_norm.mpr hu⟩, ?_, ?_⟩
    · simp [p]
    · change g.val = g.val.re • (1 : Quaternion ℝ) + ‖p‖ • ‖p‖⁻¹ • p
      rw [smul_inv_smul₀ (norm_ne_zero_iff.mpr hp)]
      exact he

/-- Uniform probability on the unit three-sphere. -/
def spinProb : ProbabilityMeasure K :=
  ⟨((volume : Measure (Quaternion ℝ)).toSphere univ)⁻¹ •
      (volume : Measure (Quaternion ℝ)).toSphere,
    ⟨by rw [Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel
      (Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero _)) (measure_ne_top _ _)]⟩⟩

private lemma spinProb_map (T : K → K) (hm : Measurable T)
    (q : Quaternion ℝ ≃ₗᵢ[ℝ] Quaternion ℝ) (hq : ∀ x : K, (T x).val = q x.val) :
    (spinProb : Measure K).map T = (spinProb : Measure K) := by
  apply Measure.ext
  intro S hs
  rw [Measure.map_apply hm hs]
  let m := (volume : Measure (Quaternion ℝ)).toSphere
  change (m univ)⁻¹ • m (T ⁻¹' S) = (m univ)⁻¹ • m S
  unfold m
  rw [Measure.toSphere_apply' _ (hm hs),Measure.toSphere_apply' _ hs]
  have eq : Ioo (0:ℝ) 1 • ((↑) '' (T ⁻¹' S) : Set (Quaternion ℝ)) =
      q ⁻¹' (Ioo (0:ℝ) 1 • ((↑) '' S : Set (Quaternion ℝ))) := by
    ext x
    constructor
    · rintro ⟨r,hr,_,⟨w,hw,rfl⟩,rfl⟩
      exact ⟨r,hr,_,⟨T w,hw,rfl⟩,by rw [hq,map_smul]⟩
    · rintro ⟨r,hr,_,⟨w,hw,rfl⟩,e⟩
      let v : K := ⟨q.symm w.val,mem_sphere_zero_iff_norm.mpr (by rw [q.symm.norm_map,norm_K])⟩
      have hv : T v = w := Subtype.ext ((hq v).trans (q.apply_symm_apply _))
      refine ⟨r,hr,_,⟨v,show T v ∈ S by rwa [hv],rfl⟩,?_⟩
      exact q.injective (by rw [map_smul, ← hq, hv]; exact e)
  rw [eq,q.measurePreserving.measure_preimage_emb q.toHomeomorph.measurableEmbedding]

instance : (spinProb : Measure K).IsMulLeftInvariant where
  map_mul_left_eq_self g := by
    let q : Quaternion ℝ →ₗᵢ[ℝ] Quaternion ℝ :=
      ⟨LinearMap.mulLeft ℝ g.val,fun x => by
        change ‖g.val * x‖ = _
        rw [norm_mul,norm_K,one_mul]⟩
    have hs : Function.Surjective q := fun x =>
      ⟨star g.val * x, by
        change g.val * (star g.val * x) = _
        rw [← mul_assoc,Quaternion.self_mul_star,normSq_K,Quaternion.coe_one,one_mul]⟩
    exact spinProb_map _ (measurable_const.mul measurable_id) (.ofSurjective q hs) fun _ => rfl

instance : (spinProb : Measure K).IsMulRightInvariant where
  map_mul_right_eq_self g := by
    let q : Quaternion ℝ →ₗᵢ[ℝ] Quaternion ℝ :=
      ⟨LinearMap.mulRight ℝ g.val,fun x => by
        change ‖x * g.val‖ = _
        rw [norm_mul,norm_K,mul_one]⟩
    have hs : Function.Surjective q := fun x =>
      ⟨x * star g.val, by
        change x * star g.val * g.val = _
        rw [mul_assoc,Quaternion.star_mul_self,normSq_K,Quaternion.coe_one,mul_one]⟩
    exact spinProb_map _ (measurable_id.mul measurable_const) (.ofSurjective q hs) fun _ => rfl

end BorelEquidecomposition.Angular
