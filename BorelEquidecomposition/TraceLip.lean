module
public import BorelEquidecomposition.ArcPolynomial
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.MeanValue

/-! The diagonal matrix coefficients of degree d are O(d)-Lipschitz.
Apply Chebyshev's endpoint inequality after restricting to an interval.
On the unit quaternion sphere the distance squared is twice the deficit
of the real coordinate. -/
@[expose] public section
noncomputable section
open Polynomial Set
namespace BorelEquidecomposition.Angular.Harmonic

theorem poly_difference {n : ℕ} {p : ℝ[X]} (hn : 0 < n) (h : p.natDegree ≤ n)
    (hu : ∀ t ∈ Icc (-1:ℝ) 1, |p.eval t| ≤ 1) {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 1) :
    p.eval 1 - p.eval t ≤ 2 * (n:ℝ)^2 * (1-t) := by
  by_cases hl : t < 0
  · have h₁ := (abs_le.mp (hu 1 (right_mem_Icc.mpr (by norm_num)))).2
    have h₂ := (abs_le.mp (hu t ht)).1
    have h₃ : (1:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [mul_nonneg (sq_nonneg (n:ℝ)) (neg_nonneg.mpr hl.le)]
  rcases ht.2.eq_or_lt with e|lt
  · simp [e]
  obtain ⟨x,hx,hx'⟩ := exists_hasDerivAt_eq_slope _ _ lt p.continuous.continuousOn
    (fun x _ => p.hasDerivAt x)
  let q : ℝ[X] := C (1/2) * X + C (x - 1/2)
  have dn : q.natDegree ≤ 1 :=
    natDegree_add_le_of_degree_le ((natDegree_C_mul_le ..).trans (by simp)) (by simp)
  have hh : (p.comp q).natDegree ≤ n :=
    natDegree_comp_le.trans ((Nat.mul_le_mul h dn).trans (by simp))
  have he : ∀ r ∈ Icc (-1:ℝ) 1, |(p.comp q).eval r| ≤ 1 := by
    intro r hr
    rw [eval_comp]
    apply hu
    simp only [q,eval_add,eval_mul,eval_C,eval_X,mem_Icc]
    constructor <;> linarith [hx.1,hx.2,hr.1,hr.2]
  have b := Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one (k := 1)
    le_rfl (degree_le_of_natDegree_le hh) he
  simp only [Function.iterate_one,Chebyshev.derivative_T_eval_one,Int.cast_natCast,
    derivative_comp,eval_mul,eval_comp] at b
  have q1 : q.eval 1 = x := by simp [q]
  have q2 : (derivative q).eval 1 = 1/2 := by simp [q]
  rw [q1,q2,hx'] at b
  exact (div_le_iff₀ (sub_pos.mpr lt)).mp (by linarith only [b])

theorem arc_diag {n : ℕ} (hn : 0 < n) {f : K → ℝ} (hu : ∀ g, |f g| ≤ 1)
    (h1 : f 1 = 1) (harc : ∀ u : K, u.val.re = 0 → Arc u n f) (g : K) :
    1 - f g ≤ 2 * (n:ℝ)^2 * (dist g 1)^2 := by
  obtain ⟨u,hz,hg⟩ := exists_spin_plane g
  obtain ⟨p,q,hp,_,he⟩ := harc u hz
  have both (t s : ℝ) (hs : s^2 = 1 - t^2) : |p.eval t + s * q.eval t| ≤ 1 := by
    let w : K := ⟨_,mem_sphere_zero_iff_norm.mpr (show ‖t • (1:Quaternion ℝ) + s • u.val‖ = 1 by
      nlinarith [norm_spin_plane u hz t s,norm_nonneg (t • (1:Quaternion ℝ) + s • u.val)])⟩
    rw [← he w t s rfl]
    exact hu _
  have hpb (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) : |p.eval t| ≤ 1 := by
    have hs := Real.sq_sqrt (show 0 ≤ 1 - t^2 by nlinarith [ht.1,ht.2])
    have a := abs_le.mp (both _ _ hs)
    have b := abs_le.mp (both t (-Real.sqrt (1-t^2)) (by rwa [neg_sq]))
    exact abs_le.mpr (by constructor <;> linarith)
  have p1 : p.eval 1 = 1 := by
    have e := he 1 1 0 (by simp)
    simpa [h1] using e.symm
  have eps : (dist g 1)^2 = 2 * (1-g.val.re) := by
    change (dist g.val (1 : Quaternion ℝ))^2 = _
    rw [dist_eq_norm,sq,← Quaternion.normSq_eq_norm_mul_self,Quaternion.normSq_def']
    have h := normSq_K g
    rw [Quaternion.normSq_def'] at h
    simp
    linarith
  have hl := poly_difference hn hp hpb (show g.val.re ∈ Icc (-1:ℝ) 1 from
    ⟨by nlinarith [spin_re_sq g],by nlinarith [spin_re_sq g]⟩)
  rw [p1] at hl
  have b := (abs_le.mp (both g.val.re (-Real.sqrt (1-g.val.re^2))
    (by rw [neg_sq]; exact Real.sq_sqrt (sub_nonneg.mpr (spin_re_sq g))))).2
  rw [he _ _ _ hg,eps]
  linarith

theorem diag_bound {v : C(Ω,ℝ)} (hv : pair v v = 1) (g : K) :
    |pair (move g v) v| ≤ 1 := by
  have a := pair_nonneg (move g v - v)
  have b := pair_nonneg (move g v + v)
  simp only [map_sub,map_add,LinearMap.add_apply,LinearMap.sub_apply,
    move_pair,hv,pair_comm v (move g v)] at a b
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem diag_lip {n : ℕ} {v : C(Ω,ℝ)} (h : v ∈ H n) (hv : pair v v = 1) (x y : K) :
    pair (move x v) v - pair (move y v) v ≤ 20 * (n+1:ℝ) * dist x y := by
  let f := fun g => pair (move g v) v
  let d := 4*(n+1)+4
  have h1 : f 1 = 1 := by simp [f,hv]
  have step := arc_diag (n := d) (by unfold d; omega) (diag_bound hv) h1
    (fun u hu => Arc.dual_move hu (H_le_P n h) v) (x * y⁻¹)
  have di : dist (x*y⁻¹) (1:K) = dist x y := by
    change dist (x.val*(y⁻¹:K).val) (1:Quaternion ℝ) = dist x.val y.val
    rw [dist_eq_norm,dist_eq_norm, show (1:Quaternion ℝ) = y.val*(y⁻¹:K).val from
      (congrArg Subtype.val (mul_inv_cancel y)).symm,← sub_mul,norm_mul,norm_K,mul_one]
  have vv : f (x*y⁻¹) = pair (move x v) (move y v) := by
    simp only [f,move_mul,move_adj y⁻¹,inv_inv]
  unfold f at vv
  rw [di,vv] at step
  let w := move x v - move y v
  have j : pair w w ≤ (2 * (d:ℝ) * dist x y)^2 := by
    simp only [w,map_sub,LinearMap.sub_apply,move_pair,hv,pair_comm (move y v) (move x v)]
    linarith
  have k : pair w v ^ 2 ≤ pair w w := by
    have a := pair_nonneg (w - pair w v • v)
    simp only [map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,
      smul_eq_mul,pair_comm v w,hv] at a
    linarith
  have l : pair w v ≤ 2 * (d:ℝ) * dist x y := by
    nlinarith only [k.trans j,show 0 ≤ 2 * (d:ℝ) * dist x y by positivity]
  have hl : 2 * (d:ℝ) ≤ 20 * (n+1:ℝ) := by unfold d; push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
  simpa [w] using l.trans (mul_le_mul_of_nonneg_right hl dist_nonneg)

end BorelEquidecomposition.Angular.Harmonic
