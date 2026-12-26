module

public import BorelEquidecomposition.HarmonicSlice

/-!
# A growing lower bound for the layer dimensions

The `n+2` monomials of degree `n+1` in two coordinates are independent modulo
the lower-degree space. Restricting to a plane `y = bx` detects a single top
coefficient there, then varying the slope detects each original coefficient.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Module Polynomial Filter
open scoped RealInnerProductSpace Topology

namespace BorelEquidecomposition.Angular.Harmonic

private def binary (n : ℕ) (i : Fin (n+2)) := mono (n+1-i.val) i.val 0

private theorem binary_mem (n : ℕ) (i : Fin (n+2)) : binary n i ∈ P (n+1) :=
  mono_mem_P (by omega)

private theorem eval_binary (n : ℕ) (c : Fin (n+2) → ℝ) (b t u : ℝ)
    (h : t^2 + (b*t)^2 + u^2 = 1) :
    (∑ i, c i • binary n i : C(Ω,ℝ)) (point t (b*t) u h) =
      (∑ i, c i * b^i.val) * t^(n+1) := by
  rw [ContinuousMap.sum_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ContinuousMap.smul_apply, smul_eq_mul, binary, mono_point, pow_zero, mul_one,
    mul_pow]
  have he : t^(n+1) = t^(n+1-i.val) * t^i.val := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  rw [he]
  ring

private theorem top_coeff_zero (n : ℕ) (c : Fin (n+2) → ℝ)
    (h : (∑ i, c i • binary n i) ∈ P n) (b : ℝ) : (∑ i, c i * b^i.val) = 0 := by
  obtain ⟨p,hp,ep⟩ := slice h b
  have he : p = C (∑ i, c i * b^i.val) * X^(n+1) := by
    apply eq_of_infinite_eval_eq
    have hc : Continuous (fun t : ℝ ↦ t^2 + (b*t)^2) := by fun_prop
    have ht : ∀ᶠ t : ℝ in 𝓝 0, t^2 + (b*t)^2 < 1 :=
      hc.continuousAt.eventually_lt continuousAt_const (by norm_num)
    obtain ⟨ε,hε,hle⟩ := Metric.eventually_nhds_iff.mp ht
    apply (Ioo_infinite hε).mono
    intro t h'
    have hlt : t^2 + (b*t)^2 < 1 := hle (by
      rw [Real.dist_eq, sub_zero, abs_of_pos h'.1]
      exact h'.2)
    let u := Real.sqrt (1 - (t^2 + (b*t)^2))
    have hu : t^2 + (b*t)^2 + u^2 = 1 := by
      rw [Real.sq_sqrt (sub_nonneg.mpr hlt.le)]
      ring
    have hs := ep t u hu
    rw [eval_binary, eval_binary] at hs
    simp only [mem_ofPred, eval_mul, eval_C, eval_pow, eval_X]
    linarith only [hs]
  have hz := coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hp)
  rwa [he, coeff_C_mul, coeff_X_pow, ite_eq_left rfl, mul_one] at hz

private theorem binary_independent (n : ℕ) (c : Fin (n+2) → ℝ)
    (h : (∑ i, c i • binary n i) ∈ P n) : ∀ i, c i = 0 := by
  have he : (∑ i, C (c i) * X^i.val : ℝ[X]) = 0 := by
    apply eq_of_infinite_eval_eq
    apply (Set.infinite_univ (α := ℝ)).mono
    intro b _
    simp only [mem_ofPred, eval_finsetSum, eval_mul, eval_pow, eval_X, eval_C, eval_zero]
    exact top_coeff_zero n c h b
  intro i
  have hh := congrArg (fun p : ℝ[X] ↦ p.coeff i.val) he
  simpa [finsetSum_coeff, coeff_C_mul, coeff_X_pow, Fin.val_inj] using hh

theorem finrank_H_lower' (n : ℕ) : n + 2 ≤ finrank ℝ (H n) := by
  have split (i : Fin (n+2)) : ∃ u : H n, binary n i - u.val ∈ P n := by
    have hm := binary_mem n i
    rw [← P_sup_H] at hm
    obtain ⟨a,ha,b,hb,he⟩ := Submodule.mem_sup.mp hm
    exact ⟨⟨b,hb⟩, by change binary n i - b ∈ P n; rwa [← he, add_sub_cancel_right]⟩
  choose u hu using split
  have hi : LinearIndependent ℝ u := by
    apply Fintype.linearIndependent_iff.mpr
    intro c h
    refine binary_independent n c ?_
    have hp := (P n).sum_mem (t := Finset.univ)
      (fun i _ ↦ (P n).smul_mem (c i) (hu i))
    have hz := congrArg (H n).subtype h
    simp only [map_sum, map_smul, map_zero, Submodule.coe_subtype] at hz
    simp only [smul_sub, Finset.sum_sub_distrib, hz, sub_zero] at hp
    exact hp
  simpa using hi.fintype_card_le_finrank

theorem finrank_H_lower (n : ℕ) : n + 1 ≤ finrank ℝ (H n) :=
  (Nat.le_succ _).trans (finrank_H_lower' n)

end BorelEquidecomposition.Angular.Harmonic
