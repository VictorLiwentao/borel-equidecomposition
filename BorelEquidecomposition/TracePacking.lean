module

public import BorelEquidecomposition.ThresholdCentres
public import Mathlib.Data.Nat.Log

/-! A separated orbit with a large mean correlation takes up a definite
part of the L² mass. The dimension-three ball estimate is essential. -/
@[expose] public section
noncomputable section
open MeasureTheory Metric Set
namespace BorelEquidecomposition.Angular

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

omit [MetricSpace X] [MeasurableSpace X] [BorelSpace X] in
private theorem many_large {f : X → ℝ} {S : Finset X} {a : ℝ}
    (ha : 0 ≤ a) (hf : ∀ x, f x ≤ 1)
    (hm : S.card * a ≤ ∑ x ∈ S, f x) :
    S.card * a / 2 ≤ ((S.filter (fun x => a/2 ≤ f x)).card : ℝ) := by
  classical
  have h : ∑ x ∈ S, f x ≤ ∑ x ∈ S, ((if a/2 ≤ f x then (1:ℝ) else 0) + a/2) := by
    refine Finset.sum_le_sum fun x _ => ?_
    split <;> linarith [hf x]
  rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,Finset.sum_const,
    nsmul_eq_mul,nsmul_eq_mul,mul_one] at h
  linarith

theorem trace_packing {m : Measure X} [IsProbabilityMeasure m] (S : Finset X)
    {b r a L : ℝ} (hb : 0 < b) (hr : 0 < r) (hr' : r ≤ 1) (ha : 0 < a)
    (hl : 0 ≤ L) (hs : L * r ≤ a / 4)
    (hvol : ∀ x : X, ∀ t : ℝ, 0 < t → t ≤ 1 → b*t^3 ≤ m.real (ball x t))
    (sep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2 * r ≤ dist x y)
    {f : X → ℝ} (hi : Integrable (fun x => f x ^ 2) m)
    (hf : ∀ x, f x ≤ 1) (hlip : ∀ x y, f x - f y ≤ L * dist x y)
    (hm : S.card * a ≤ ∑ x ∈ S, f x) :
    (S.card * a / 2) * (b*r^3) * (a/4)^2 ≤ ∫ x, f x ^ 2 ∂m := by
  classical
  let T := S.filter (fun x => a/2 ≤ f x)
  let U := ⋃ x ∈ T, ball x r
  have hu : MeasurableSet U := T.measurableSet_biUnion fun _ _ => measurableSet_ball
  have hd : PairwiseDisjoint (T : Set X) (fun x => ball x r) := by
    intro x hx y hy hxy
    have hh := sep x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hxy
    exact disjoint_left.mpr fun z hz hz' => by
      have xa := mem_ball.mp hz
      have ya := mem_ball.mp hz'
      linarith [dist_triangle x z y,dist_comm z x]
  have hu' : (S.card * a / 2) * (b*r^3) ≤ m.real U := by
    unfold U
    rw [measureReal_biUnion_finset hd (fun _ _ => measurableSet_ball)]
    have hT : S.card * a / 2 ≤ (T.card:ℝ) := many_large ha.le hf hm
    refine (mul_le_mul_of_nonneg_right hT (by positivity : 0 ≤ b*r^3)).trans ?_
    simpa only [Finset.sum_const,nsmul_eq_mul] using
      (Finset.sum_le_sum (s := T) (fun x _ => hvol x r hr hr'))
  refine (mul_le_mul_of_nonneg_right hu' (sq_nonneg (a/4))).trans ?_
  rw [← smul_eq_mul,← setIntegral_const]
  apply le_trans _ (setIntegral_le_integral hi (Filter.Eventually.of_forall fun x => sq_nonneg _) (s := U))
  apply setIntegral_mono_on (integrableOn_const (measure_ne_top _ _)) hi.integrableOn hu
  intro y hy
  obtain ⟨x,hx,hxy⟩ := mem_iUnion₂.mp hy
  have h1 := (Finset.mem_filter.mp hx).2
  have h2 := mul_le_mul_of_nonneg_left (mem_ball.mp hxy).le hl
  rw [dist_comm] at h2
  have hp : a/4 ≤ f y := by linarith [hlip x y]
  exact pow_le_pow_left₀ (by positivity) hp _


def rankConst (b : ℝ) := 5 * (32 * 5 * 100^3 / b)^4

private theorem rank_arith {R D M a b : ℝ} (j : ℕ) (ha : a = (98/100:ℝ)^(2*j))
    (hm : M = 5^j) (hd : M ≤ 5 * D) (hr : 0 < R) (hb : 0 < b)
    (h : M^2 * a / 2 * (b * (a / (100*M))^3) * (a/4)^2 ≤ 1 / (R*D)) :
    R^4 ≤ rankConst b * D := by
  have mp : 0 < M := by rw [hm]; positivity
  have dp : 0 < D := by linarith
  have ap : 0 < a := by rw [ha]; positivity
  have am : 1 ≤ a^24 * M := by
    rw [ha,hm,← pow_mul,show 2*j*24 = 48*j by omega,
      pow_mul,← mul_pow]
    exact one_le_pow₀ (by norm_num)
  have lim : R * a^6 ≤ (32 * 5 * 100^3 / b) := by
    have l : R * a^6 * b * D ≤ 32 * 100^3 * M := by
      field_simp at h
      linarith only [h]
    apply (le_div_iff₀ hb).mpr
    apply le_of_mul_le_mul_right _ dp
    linarith only [l,hd]
  have u := pow_le_pow_left₀ (by positivity) lim 4
  unfold rankConst
  have j1 := mul_le_mul_of_nonneg_left am (show 0 ≤ R^4 by positivity)
  have j2 := mul_le_mul_of_nonneg_right u mp.le
  have j3 := mul_le_mul_of_nonneg_left hd (show 0 ≤ (32 * 5 * 100^3 / b)^4 by positivity)
  linarith only [j1,j2,j3]

/-- A fourth moment estimate for the number of high eigenvalues. Here
D is the frequency, R is the rank, and f is the normalized trace. -/
theorem rank_bound {m : Measure X} [IsProbabilityMeasure m] {b : ℝ} (hb : 0 < b)
    (hvol : ∀ x : X, ∀ t : ℝ, 0 < t → t ≤ 1 → b*t^3 ≤ m.real (ball x t))
    (S : ℕ → Finset X) (hc : ∀ j : ℕ, (5:ℝ)^(2*(j+1)) ≤ (S j).card)
    (sep : ∀ j : ℕ, ∀ x ∈ S j, ∀ y ∈ S j, x ≠ y → ((5:ℝ)^(j+1))⁻¹ ≤ dist x y)
    (n : ℕ) {R : ℝ} (hr : 0 < R) {f : X → ℝ}
    (hi : Integrable (fun x => f x ^ 2) m)
    (ht : (∫ x, f x ^ 2 ∂m) ≤ 1 / (R*(n+1:ℝ)))
    (hf : ∀ x, f x ≤ 1)
    (hlip : ∀ x y, f x - f y ≤ 20*(n+1:ℝ) * dist x y)
    (havg : ∀ j : ℕ, (S j).card * (98/100:ℝ)^(2*(j+1)) ≤ ∑ x ∈ S j, f x) :
    R^4 ≤ rankConst b * (n+1:ℝ) := by
  let j := Nat.log 5 (n+1)
  let M := (5:ℝ)^(j+1)
  have hD : (n:ℝ) + 1 ≤ M := by
    have hh : n + 1 < 5^(j+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 5) (n+1)
    unfold M
    exact_mod_cast hh.le
  have hm : M ≤ 5 * (n+1:ℝ) := by
    unfold M
    rw [pow_succ']
    exact_mod_cast Nat.mul_le_mul_left 5 (Nat.pow_log_le_self 5 (Nat.succ_ne_zero n))
  have mp : 0 < M := by positivity
  let a := (98/100:ℝ)^(2*(j+1))
  have ap : 0 < a := by positivity
  have al : a ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  let r := a / (100*M)
  have rp : 0 < r := by positivity
  have rl : r ≤ 1 := (div_le_iff₀ (by positivity : 0 < 100*M)).mpr (by linarith [(Nat.cast_nonneg (α := ℝ) n)])
  have hl : 20 * (n+1:ℝ) * r ≤ a / 4 := by
    unfold r
    rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < 100*M)]
    nlinarith
  have hs : ∀ x ∈ S j, ∀ y ∈ S j, x ≠ y → 2*r ≤ dist x y := by
    intro x hx y hy hn
    apply le_trans _ (sep j x hx y hy hn)
    change 2 * (a / (100*M)) ≤ M⁻¹
    field_simp
    linarith
  have hp := trace_packing (S j) hb rp rl ap (by positivity) hl hvol hs hi hf hlip (havg j)
  have hcard : M^2 ≤ ((S j).card:ℝ) := by
    unfold M
    rw [← pow_mul,Nat.mul_comm]
    exact hc j
  refine rank_arith (M := M) (a := a) (j+1) rfl rfl hm hr hb (le_trans ?_ (hp.trans ht))
  gcongr

end BorelEquidecomposition.Angular
