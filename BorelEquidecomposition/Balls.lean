module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.IsometricSMul
public import Mathlib.Algebra.Group.Action.Pretransitive
public import Mathlib.Algebra.Group.Pointwise.Set.Scalar
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-! A uniform bound for finite covers in finite-dimensional normed spaces. -/

@[expose] public section

open Metric Set
open scoped Pointwise

namespace BorelEquidecomposition

/-- One choice of N works at every radius and every number of doublings.
The centres are chosen before any subset of the ball is specified. -/
theorem ballCover (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ N : ℕ, 0 < N ∧ ∀ j : ℕ, ∀ r : ℝ, 0 < r → ∃ T : Finset E,
      T.card ≤ N^j ∧ ∀ x ∈ closedBall (0:E) (2^j*r), ∃ t ∈ T, dist x t ≤ r := by
  classical
  let : ProperSpace E := FiniteDimensional.proper_real E
  obtain ⟨s,_,hs,hcover⟩ :=
    (isCompact_closedBall (0:E) 2).finite_cover_balls (one_pos : (0:ℝ) < 1)
  let U := hs.toFinset
  have base (x : E) (hx : ‖x‖ ≤ 2) : ∃ t ∈ U, dist x t ≤ 1 := by
    have hx' : x ∈ closedBall (0:E) 2 := by simpa [mem_closedBall] using hx
    obtain ⟨t,ht,hm⟩ := mem_iUnion₂.mp (hcover hx')
    exact ⟨t,hs.mem_toFinset.mpr ht,(mem_ball.mp hm).le⟩
  have scale (R : ℝ) (hR : 0 < R) (x : E) (hx : ‖x‖ ≤ 2 * R) :
      ∃ t ∈ U, dist x (R • t) ≤ R := by
    have hsmall : ‖R⁻¹ • x‖ ≤ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR),
        inv_mul_le_iff₀ hR, mul_comm]
      exact hx
    obtain ⟨t,ht,hd⟩ := base _ hsmall
    have h := mul_le_mul_of_nonneg_left hd hR.le
    rw [mul_one] at h
    have he := dist_smul₀ R (R⁻¹ • x) t
    rw [smul_inv_smul₀ hR.ne',Real.norm_eq_abs,abs_of_pos hR] at he
    exact ⟨t,ht,he.trans_le h⟩
  obtain ⟨u,hu,_⟩ := base 0 (by simp)
  refine ⟨U.card,Finset.card_pos.mpr ⟨u,hu⟩,?_⟩
  intro j
  induction j with
  | zero =>
    intro r _
    refine ⟨{0},by simp,?_⟩
    intro x hx
    exact ⟨0,by simp,by simpa using mem_closedBall.mp hx⟩
  | succ j ih =>
    intro r hr
    obtain ⟨T,hT,hcov⟩ := ih r hr
    let R := (2:ℝ)^j * r
    let f (p : E × E) := R • p.1 + p.2
    refine ⟨(U ×ˢ T).image f,?_,?_⟩
    · refine Finset.card_image_le.trans ?_
      rw [Finset.card_product,pow_succ']
      exact Nat.mul_le_mul_left _ hT
    · intro x hx
      have hR : 0 < R := by unfold R; positivity
      have hx' : ‖x‖ ≤ 2 * R := by
        simpa [R,pow_succ',mul_assoc] using mem_closedBall.mp hx
      obtain ⟨u,hu,hu'⟩ := scale R hR x hx'
      have hm : x - R • u ∈ closedBall (0:E) (2^j*r) := by
        rw [mem_closedBall,dist_zero_right]
        rwa [dist_eq_norm] at hu'
      obtain ⟨t,ht,ht'⟩ := hcov _ hm
      refine ⟨f (u,t),Finset.mem_image.mpr ⟨(u,t),Finset.mem_product.mpr ⟨hu,ht⟩,rfl⟩,?_⟩
      change dist x (R • u + t) ≤ r
      simpa only [dist_eq_norm,sub_add_eq_sub_sub] using ht'

private theorem square_le_two_pow (j : ℕ) (hj : 4 ≤ j) :
    (j : ℝ)^2 ≤ 2^j := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    have h : (4:ℝ) ≤ j := by exact_mod_cast hj
    rw [pow_succ (2:ℝ) j,Nat.cast_succ]
    nlinarith

/-- Choose the number k of halvings in the folding argument. A ball whose
radius grows linearly in k can be covered by strictly fewer than 2^k balls
of a fixed radius. This avoids choosing coordinate cubes or rounding radii. -/
theorem linearBallCover (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {r R L : ℝ} (hr : 0 < r) (hR : 0 ≤ R) :
    ∃ k : ℕ, 0 < k ∧ ∃ T : Finset E, T.Nonempty ∧ T.card < 2^k ∧
      ∀ x ∈ closedBall (0:E) (R + (k:ℝ)*L), ∃ t ∈ T, dist x t ≤ r := by
  obtain ⟨N,hN,hcov⟩ := ballCover E
  obtain ⟨m,hm⟩ := exists_nat_gt ((R+N*L)/r)
  let j := m + 4
  have hj : 4 ≤ j := Nat.le_add_left 4 m
  have hj' : 1 ≤ (j : ℝ) := by exact_mod_cast (show 1 ≤ j by omega)
  have hscale : R + (N:ℝ)*L ≤ (j:ℝ)*r := by
    refine ((div_lt_iff₀ hr).mp hm).le.trans ?_
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_right _ _)) hr.le
  have hrad : R + ((N*j : ℕ):ℝ)*L ≤ 2^j*r := by
    rw [Nat.cast_mul]
    calc
      _ ≤ j * (R + (N:ℝ)*L) := by
        nlinarith [le_mul_of_one_le_left hR hj']
      _ ≤ (j:ℝ) * (j*r) := mul_le_mul_of_nonneg_left hscale (by positivity)
      _ = (j:ℝ)^2*r := by ring
      _ ≤ 2^j*r := mul_le_mul_of_nonneg_right (square_le_two_pow j hj) hr.le
  obtain ⟨T,hT,hc⟩ := hcov j r hr
  obtain ⟨t,ht,_⟩ := hc 0 (mem_closedBall_self (by positivity))
  refine ⟨N*j,Nat.mul_pos hN (by omega),T,⟨t,ht⟩,hT.trans_lt ?_,?_⟩
  · rw [pow_mul]
    exact Nat.pow_lt_pow_left Nat.lt_two_pow_self (by omega)
  · exact fun x hx => hc x (closedBall_subset_closedBall hrad hx)

/-- A uniform scale version of the covering bound. Choose k and the
number of available labels first. Only then choose r to suit the open
set in the packing argument. -/
theorem uniformLinearBallCover (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (L : ℝ) :
    ∃ k : ℕ, 0 < k ∧ ∀ r : ℝ, 0 < r → ∃ T : Finset E, T.Nonempty ∧ T.card < 2^k ∧
      ∀ x ∈ closedBall (0:E) ((1 + (k:ℝ)*L)*r), ∃ t ∈ T, dist x t ≤ r := by
  classical
  obtain ⟨k,hk,T,hT,hk',hc⟩ := linearBallCover E (L := L) (r := 1) (R := 1)
    one_pos zero_le_one
  refine ⟨k,hk,fun r hr => ⟨T.image (r • ·),hT.image _,Finset.card_image_le.trans_lt hk',?_⟩⟩
  intro x hx
  have hx' : r⁻¹ • x ∈ closedBall (0:E) (1 + k*L) := by
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),
      inv_mul_le_iff₀ hr, mul_comm]
    simpa [mem_closedBall] using hx
  obtain ⟨t,ht,hd⟩ := hc _ hx'
  have h := mul_le_mul_of_nonneg_left hd hr.le
  rw [mul_one] at h
  have he := dist_smul₀ r (r⁻¹ • x) t
  rw [smul_inv_smul₀ hr.ne',Real.norm_eq_abs,abs_of_pos hr] at he
  exact ⟨r • t,Finset.mem_image.mpr ⟨t,ht,rfl⟩,he.trans_le h⟩

/-- Under a transitive isometric action the centres may be replaced by
motions, without increasing the cardinality. -/
theorem uniformLinearMotionCover (G E : Type*) [Group G] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MulAction G E]
    [MulAction.IsPretransitive G E] [IsIsometricSMul G E] (L : ℝ) :
    ∃ k : ℕ, 0 < k ∧ ∀ r : ℝ, 0 < r → ∃ T : Finset G, T.Nonempty ∧ T.card < 2^k ∧
      closedBall (0:E) ((1 + (k:ℝ)*L)*r) ⊆ (↑T : Set G) • closedBall (0:E) r := by
  classical
  obtain ⟨k,hk,hc⟩ := uniformLinearBallCover E L
  refine ⟨k,hk,?_⟩
  intro r hr
  obtain ⟨T,hT,hk',hcov⟩ := hc r hr
  choose g hg using fun t : E => MulAction.exists_smul_eq G (0:E) t
  refine ⟨T.image g,hT.image _,Finset.card_image_le.trans_lt hk',?_⟩
  intro x hx
  obtain ⟨t,ht,hd⟩ := hcov x hx
  refine Set.mem_smul.mpr ⟨g t,Finset.mem_image.mpr ⟨t,ht,rfl⟩,(g t)⁻¹ • x,?_,
    smul_inv_smul _ _⟩
  rw [mem_closedBall,← dist_smul (g t), smul_inv_smul, hg]
  exact hd

end BorelEquidecomposition
