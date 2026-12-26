module

public import BorelEquidecomposition.SpinBase

/-!
# A uniform cubic lower bound for balls on the three-sphere

A cone over a spherical cap contains a small four-ball disjoint from
a radial contraction of that same cone. Subtracting the contracted
volume saves one power of the radius.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Metric
open scoped ENNReal Pointwise

namespace BorelEquidecomposition.Angular

private def coneK (x : K) (r : ℝ) : Set (Quaternion ℝ) :=
  Ioo (0:ℝ) 1 • (Subtype.val '' ball x r)

private lemma coneK_small (x : K) (r : ℝ) :
    coneK x r ⊆ ball (0 : Quaternion ℝ) 1 := by
  rintro _ ⟨a,ha,_,⟨z,_,rfl⟩,rfl⟩
  rw [mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg ha.1.le,norm_K,mul_one]
  exact ha.2

private lemma radial_dist (x : K) (a : ℝ) (ha : a ≤ 1) :
    dist (a • x.val) x.val = 1 - a := by
  rw [dist_comm,dist_eq_norm]
  have e : x.val - a • x.val = (1-a) • x.val := by rw [sub_smul,one_smul]
  rw [e,norm_smul,norm_K,mul_one,Real.norm_of_nonneg (sub_nonneg.mpr ha)]

private lemma coneK_ring (x : K) (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1) :
    let a := 1 - r/4
    let k := 1 - r/2
    let B := ball (a • x.val) (r/8)
    let C := coneK x r
    k • C ⊆ C ∧ B ⊆ C ∧ Disjoint (k • C) B := by
  intro a k B C
  have ha : 0 < a := by unfold a; linarith
  have ha' : a ≤ 1 := by unfold a; linarith
  have hk : 0 < k := by unfold k; linarith
  have hk' : k ≤ 1 := by unfold k; linarith
  have lower (y : Quaternion ℝ) (hy : y ∈ B) : a - r/8 < ‖y‖ ∧ ‖y‖ < a + r/8 := by
    have h₁ := dist_triangle (a • x.val) y 0
    have h₂ := dist_triangle y (a • x.val) 0
    rw [dist_comm (a • x.val) y] at h₁
    simp only [dist_zero_right,norm_smul,Real.norm_of_nonneg ha.le,norm_K,mul_one] at h₁ h₂
    have h : dist y (a • x.val) < r/8 := hy
    constructor <;> linarith
  refine ⟨?_,?_,?_⟩
  · rintro _ ⟨_,⟨s,hs,z,hz,rfl⟩,rfl⟩
    exact ⟨k*s,⟨mul_pos hk hs.1,(mul_le_of_le_one_left hs.1.le hk').trans_lt hs.2⟩,z,hz,
      mul_smul k s z⟩
  · intro y hy
    obtain ⟨hl,hu⟩ := lower y hy
    have hp : 0 < ‖y‖ := by unfold a at hl; linarith
    have hu' : ‖y‖ < 1 := by unfold a at hu; linarith
    have hn : ‖‖y‖⁻¹ • y‖ = 1 := by
      rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hp.ne']
    let u : K := ⟨_,mem_sphere_zero_iff_norm.mpr hn⟩
    have e : ‖y‖ • u.val = y := smul_inv_smul₀ hp.ne' _
    refine ⟨‖y‖,⟨hp,hu'⟩,_,⟨u,?_,rfl⟩,e⟩
    change dist u.val x.val < r
    have hd := dist_triangle u.val y x.val
    have hd' := dist_triangle y (a • x.val) x.val
    have h : dist y (a • x.val) < r/8 := hy
    have hu'' := radial_dist u ‖y‖ hu'.le
    rw [e,dist_comm] at hu''
    have hx := radial_dist x a ha'
    unfold a at hl
    linarith
  · rw [Set.disjoint_left]
    rintro _ ⟨y,hy,rfl⟩ hb
    have hlo := (lower _ hb).1
    have hsmall := mem_ball_zero_iff.mp (coneK_small x r hy)
    rw [norm_smul,Real.norm_of_nonneg hk.le] at hlo
    have hlt := mul_lt_of_lt_one_right hk hsmall
    unfold a k at *
    linarith

private lemma coneK_volume (x : K) (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1) :
    (volume : Measure (Quaternion ℝ)).real (ball 0 1) / 8192 * r^3 ≤
      (volume : Measure (Quaternion ℝ)).real (coneK x r) := by
  let m := (volume : Measure (Quaternion ℝ))
  let C := coneK x r
  let B := ball ((1 - r/4) • x.val) (r/8)
  let k := 1 - r/2
  have hk : 0 < k := by unfold k; linarith
  obtain ⟨hc,hb,hd⟩ := coneK_ring x r hr hr'
  have hfin : m C ≠ ∞ := measure_ne_top_of_subset (coneK_small x r) measure_ball_ne_top
  have h : m.real (k • C ∪ B) ≤ m.real C := measureReal_mono (union_subset hc hb) hfin
  rw [measureReal_union hd measurableSet_ball (measure_ne_top_of_subset hc hfin)
    measure_ball_ne_top] at h
  have hs : m.real (k • C) = k^4 * m.real C := by
    rw [measureReal_def,Measure.addHaar_smul_of_nonneg _ hk.le,Quaternion.finrank_eq_four,
      ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
    rfl
  have ht : m.real B = (r/8)^4 * m.real (ball 0 1) := by
    unfold B
    rw [measureReal_def,Measure.addHaar_ball _ _ (by positivity),Quaternion.finrank_eq_four,
      ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
    rfl
  rw [hs,ht] at h
  have h₄ : 1 - 2*r ≤ k^4 := by
    have aux : 0 ≤ (k-1)^2 * (k^2 + 2*k + 3) := by positivity
    unfold k at *
    linarith
  apply le_of_mul_le_mul_left _ hr
  change r * (m.real (ball 0 1) / 8192 * r^3) ≤ r * m.real C
  linarith only [h,mul_le_mul_of_nonneg_right h₄ (show 0 ≤ m.real C from measureReal_nonneg)]

theorem spinProb_ball : ∃ b : ℝ, 0 < b ∧ ∀ x : K, ∀ r : ℝ, 0 < r → r ≤ 1 →
    b*r^3 ≤ (spinProb : Measure K).real (ball x r) := by
  let m := (volume : Measure (Quaternion ℝ))
  have h₀ : 0 < m.real (ball 0 1) :=
    ENNReal.toReal_pos (measure_ball_pos m 0 zero_lt_one).ne' measure_ball_ne_top
  have h₁ : 0 < (m.toSphere univ).toReal :=
    ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero _))
      (measure_ne_top _ _)
  refine ⟨(m.toSphere univ).toReal⁻¹ * (4 * (m.real (ball 0 1) / 8192)), by positivity, ?_⟩
  intro x r hr hr'
  change _ ≤ ((m.toSphere univ)⁻¹ * m.toSphere (ball x r)).toReal
  rw [Measure.toSphere_apply' _ measurableSet_ball,Quaternion.finrank_eq_four,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_mul,ENNReal.toReal_natCast,
    mul_assoc,mul_assoc]
  norm_num only [Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (coneK_volume x r hr hr')
    (by norm_num)) (by positivity)

end BorelEquidecomposition.Angular
