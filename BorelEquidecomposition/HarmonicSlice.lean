module

public import BorelEquidecomposition.HarmonicLayer
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Two hemispheres and the axisymmetric subspace

On the plane `y = b x`, average over the two possible signs of the third
coordinate. All odd powers of that coordinate disappear. The remaining powers
are polynomials in `x` since the square is `1 - (1+b²)x²`. In particular the
restriction of a latitude-constant function to the meridian `b=0` is polynomial.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Module Polynomial
open scoped RealInnerProductSpace

namespace BorelEquidecomposition.Angular.Harmonic

def point (t y u : ℝ) (h : t^2 + y^2 + u^2 = 1) : Ω :=
  ⟨WithLp.toLp 2 ![t,y,u], mem_sphere_zero_iff_norm.mpr (by
    have hs : ‖(WithLp.toLp 2 ![t,y,u] : E)‖^2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simpa [Real.norm_eq_abs, sq_abs] using h
    exact (sq_eq_one_iff.mp hs).resolve_right (by
      have := norm_nonneg (WithLp.toLp 2 ![t,y,u] : E)
      linarith))⟩

theorem mono_point (a b c : ℕ) (t y u : ℝ) (h : t^2 + y^2 + u^2 = 1) :
    mono a b c (point t y u h) = t^a * y^b * u^c := by
  rw [mono_apply]
  rfl

theorem slice {n : ℕ} {f : C(Ω,ℝ)} (hf : f ∈ P n) (b : ℝ) :
    ∃ p : ℝ[X], p.natDegree ≤ n ∧ ∀ (t u : ℝ) (h : t^2 + (b*t)^2 + u^2 = 1),
      f (point t (b*t) u h) + f (point t (b*t) (-u) (by rwa [neg_sq])) = 2 * p.eval t := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    rcases hf with ⟨i,j,k,hk,rfl⟩
    rcases Nat.even_or_odd k with he | ho
    · obtain ⟨l,rfl⟩ := even_iff_exists_two_mul.mp he
      let Y : ℝ[X] := C b * X
      let D : ℝ[X] := 1 - X^2 - Y^2
      have hY : Y.natDegree ≤ 1 := (natDegree_C_mul_le b X).trans_eq natDegree_X
      have hD : D.natDegree ≤ 2 := by
        apply (natDegree_sub_le _ _).trans
        apply max_le
        · apply (natDegree_sub_le _ _).trans
          simp
        · rw [natDegree_pow]
          omega
      refine ⟨X^i * Y^j * D^l, ?_, ?_⟩
      · refine natDegree_mul_le.trans ?_
        have hj : (Y^j).natDegree ≤ j := by
          rw [natDegree_pow]
          exact (Nat.mul_le_mul_left _ hY).trans_eq (Nat.mul_one j)
        have hl : (D^l).natDegree ≤ 2*l := by
          rw [natDegree_pow]
          exact (Nat.mul_le_mul_left _ hD).trans_eq (Nat.mul_comm _ _)
        have hij : (X^i * Y^j).natDegree ≤ i+j :=
          natDegree_mul_le.trans (Nat.add_le_add (natDegree_X_pow i).le hj)
        omega
      · intro t u h
        have hd : D.eval t = u^2 := by
          simp [D,Y]
          linarith
        simp only [mono_point, eval_mul, eval_pow, eval_X, hd, pow_mul, neg_sq]
        simp only [Y, eval_mul, eval_C, eval_X]
        ring
    · refine ⟨0, by simp, ?_⟩
      intro t u h
      rw [mono_point, mono_point, ho.neg_pow, eval_zero]
      ring
  | zero => exact ⟨0, by simp, by simp⟩
  | add f g _ _ h₁ h₂ =>
    obtain ⟨p,hp,ep⟩ := h₁
    obtain ⟨q,hq,eq⟩ := h₂
    refine ⟨p+q, (natDegree_add_le _ _).trans (max_le hp hq), ?_⟩
    intro t u h
    rw [ContinuousMap.add_apply, ContinuousMap.add_apply, eval_add]
    linarith only [ep t u h, eq t u h]
  | smul r f _ h₁ =>
    obtain ⟨p,hp,ep⟩ := h₁
    refine ⟨r • p, (natDegree_smul_le _ _).trans hp, ?_⟩
    intro t u h
    rw [ContinuousMap.smul_apply, ContinuousMap.smul_apply, eval_smul, ← smul_add, ep]
    simp only [smul_eq_mul]
    ring

theorem latitude_poly {n : ℕ} {f : C(Ω,ℝ)} (hf : f ∈ P n)
    (hfz : ∀ x y : Ω, z x = z y → f x = f y) :
    ∃ p : ℝ[X], p.natDegree ≤ n ∧ ∀ x, f x = p.eval (z x) := by
  obtain ⟨p,hp,ep⟩ := slice hf 0
  refine ⟨p,hp,fun x ↦ ?_⟩
  have hz : 0 ≤ 1 - z x^2 := by
    have h := Zonal.z_mem x
    nlinarith [h.1,h.2]
  let u := Real.sqrt (1 - z x^2)
  have hh : z x^2 + (0*z x)^2 + u^2 = 1 := by
    rw [Real.sq_sqrt hz]
    ring
  have h := ep (z x) u hh
  rw [hfz (point _ _ _ hh) x rfl, hfz (point (z x) (0*z x) (-u) (by rwa [neg_sq])) x rfl] at h
  linarith

theorem eval_mem_P {n : ℕ} {f : C(Ω,ℝ)} {p : ℝ[X]} (hp : p.natDegree ≤ n)
    (ep : ∀ x, f x = p.eval (z x)) : f ∈ P n := by
  have eq : f = ∑ i ∈ Finset.range (n+1), p.coeff i • coord 0 ^ i := by
    ext x
    rw [ep, ContinuousMap.sum_apply]
    have h := congrArg (Polynomial.eval (z x))
      (p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hp))
    rw [h, eval_finsetSum]
    exact Finset.sum_congr rfl (fun i _ ↦ by simp [z])
  rw [eq]
  exact (P n).sum_mem (fun i hi ↦ (P n).smul_mem _ (P_mono
    (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) (pow_mem_P (coord_mem_P 0) i)))

/-- For functions constant on latitudes, the top coefficient is the only
freedom left after orthogonality to all lower degrees. -/
theorem zonal_dependent {n : ℕ} {f g : C(Ω,ℝ)} (hf : f ∈ H n) (hg : g ∈ H n)
    (hfz : ∀ x y : Ω, z x = z y → f x = f y) (hgz : ∀ x y : Ω, z x = z y → g x = g y) :
    ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ a • f + b • g = 0 := by
  obtain ⟨p,hp,ep⟩ := latitude_poly hf.1 hfz
  obtain ⟨q,hq,eq⟩ := latitude_poly hg.1 hgz
  have aux : ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ a * p.coeff (n+1) + b * q.coeff (n+1) = 0 := by
    by_cases h : p.coeff (n+1) = 0
    · exact ⟨1,0,Or.inl one_ne_zero,by simp [h]⟩
    · exact ⟨-q.coeff (n+1),p.coeff (n+1),Or.inr h,by ring⟩
  obtain ⟨a,b,hab,h⟩ := aux
  refine ⟨a,b,hab,Submodule.disjoint_def.mp (P_disjoint_H n) _
    (eval_mem_P (p := a • p + b • q) ?_ ?_)
    ((H _).add_mem ((H _).smul_mem a hf) ((H _).smul_mem b hg))⟩
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [coeff_add, coeff_smul, coeff_smul, smul_eq_mul, smul_eq_mul]
    by_cases h' : i = n+1
    · rwa [h']
    · rw [coeff_eq_zero_of_natDegree_lt (show p.natDegree < i by omega),
        coeff_eq_zero_of_natDegree_lt (show q.natDegree < i by omega)]
      ring
  · intro x
    simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, ep, eq, eval_add, eval_smul]

end BorelEquidecomposition.Angular.Harmonic
