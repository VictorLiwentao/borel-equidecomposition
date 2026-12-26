module

public import BorelEquidecomposition.Balls
public import BorelEquidecomposition.Packing

/-! Euclidean absorption. A dyadic covering of balls replaces the half-open
grid in Section 4. A point lying in several covering balls is assigned its
first possible label by foldCover. -/
@[expose] public section

open MeasureTheory Set Metric
open scoped Pointwise
namespace BorelEquidecomposition
variable {G E : Type*} [Group G] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MulAction G E] [IsIsometricSMul G E]

omit [NormedSpace ℝ E] in
/-- A word of length n moves a ball into a ball of linearly larger radius. -/
theorem reach_ball [DecidableEq G] (S : Finset G) {r : ℝ} (hr : 0 < r)
    (hs : ∀ s ∈ S, dist (s • (0:E)) 0 ≤ r) (n : ℕ) :
    Compression.reach S n (closedBall (0:E) r) ⊆ closedBall 0 ((1+(n:ℝ))*r) := by
  induction n with
  | zero => simp [Compression.reach]
  | succ n ih =>
    rw [Compression.reach_add]
    intro x hx
    obtain ⟨s,hg,y,hy,rfl⟩ := mem_smul.mp hx
    have hs' : dist (s • (0:E)) 0 ≤ r := by
      change s ∈ (insert (1:G) S)^(1:ℕ) at hg
      rw [pow_one] at hg
      rcases Finset.mem_insert.mp hg with rfl|hg
      · simpa using hr.le
      exact hs s hg
    rw [mem_closedBall]
    have hd : dist (s • y) (s • (0:E)) = dist y 0 :=
      (IsometryEquiv.constSMul s).isometry.dist_eq _ _
    refine (dist_triangle _ (s • (0:E)) _).trans ?_
    rw [hd,Nat.cast_succ]
    linarith [mem_closedBall.mp (ih hy)]

variable [MulAction.IsPretransitive G E]

variable [MeasurableSpace E]

/-- The displacement and movement bounds of Proposition 4.1, with a bound
on the generator count independent of scale. -/
def SmallGap (G : Type*) [Group G] [MulAction G E] (μ : Measure E) : Prop :=
  ∃ L : ℕ, ∃ η : ℝ, 0 < η ∧ ∀ r : ℝ, 0 < r → r < 1 → ∃ S : Finset G,
    S.Nonempty ∧ S.card ≤ L ∧ (∀ g ∈ S, g⁻¹ ∈ S) ∧
    (∀ g ∈ S, dist (g • (0:E)) 0 ≤ r) ∧ TvGap S univ μ η

variable [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
  {μ : Measure E} [μ.WeaklyRegular] [SMulInvariantMeasure G E μ]

/-- Absorption at every scale follows from the two-centre displacement estimate.
The radius is chosen only after bounding the number of output labels. -/
theorem absorption_of_smallGap (gap : SmallGap G μ) : AbsorptionPrinciple G μ := by
  classical
  let : ProperSpace E := FiniteDimensional.proper_real E
  obtain ⟨L,η,hη,hgap⟩ := gap
  let C := L * ⌈8 * (L + 1 : ℝ) / η⌉₊
  obtain ⟨k,_,cov⟩ := uniformLinearMotionCover G E (C:ℝ)
  intro P U hp ho hu
  obtain ⟨r₀,hr₀,v,vU,vs⟩ := pack_balls G ho hu (2^k*C)
  let r := min r₀ (1/2)
  have hr : 0 < r := lt_min hr₀ (by norm_num)
  have hr₀' : r ≤ r₀ := min_le_left ..
  obtain ⟨S,hs,hL,sym,speed,disp⟩ := hgap r hr
    (lt_of_le_of_lt (min_le_right ..) (by norm_num))
  let c := Compression.capacity S η
  have hc : 0 < c := by
    have := Finset.card_pos.mpr hs
    unfold c Compression.capacity
    exact Nat.mul_pos this (Nat.ceil_pos.mpr (by positivity))
  have hC : c ≤ C := by
    apply Nat.mul_le_mul hL
    apply Nat.ceil_mono
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add (Nat.cast_le.mpr hL) le_rfl) (by norm_num)) hη.le
  let K := closedBall (0:E) ((1+k*(C:ℝ))*r)
  let D := closedBall (0:E) r
  have hreach : Compression.reach S (k*c) D ⊆ K := by
    refine (reach_ball S hr speed _).trans (closedBall_subset_closedBall ?_)
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hC) (Nat.cast_nonneg k))) hr.le
  obtain ⟨V,hv,strict,hcover⟩ := cov r hr
  have op : IsOpen (ball (0:E) r) := isOpen_ball
  have sub : ball (0:E) r ⊆ motions ({1} : Finset G) D :=
    fun x hx => ⟨1,Finset.mem_singleton_self _,x,ball_subset_closedBall hx,one_smul G x⟩
  obtain ⟨R,hR⟩ := compact_cover_of_open hp op (nonempty_ball.mpr hr) sub
  have src : P ⊆ (↑(insert 1 R) : Set G) • D := by
    intro x hx
    obtain ⟨g,hg,y,hy,rfl⟩ := hR hx
    exact mem_smul.mpr ⟨g,Finset.mem_insert_of_mem hg,y,hy,rfl⟩
  have nl : V.card * c ≤ 2^k * C := Nat.mul_le_mul strict.le hC
  have inc : D ⊆ closedBall (0:E) r₀ := closedBall_subset_closedBall hr₀'
  exact absorption_of_packing (μ := μ) hη sym
    (fun Z _ hz hn => disp.testGap hη sym (subset_univ Z) hz hn)
    measurableSet_closedBall (isCompact_closedBall _ _) hreach hv hcover
    strict hc (Finset.insert_nonempty ..) src v
    (fun i hi x hx => vU i (hi.trans_le nl) x (inc hx))
    (fun i hi j hj x hx y hy => vs i (hi.trans_le nl) j (hj.trans_le nl) x (inc hx) y (inc hy))

end BorelEquidecomposition
