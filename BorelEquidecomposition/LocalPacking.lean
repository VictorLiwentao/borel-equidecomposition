module

public import BorelEquidecomposition.Packing

/-! The finite step of the packing criterion in Section 5. No isometry
assumption is needed here. Speed need only hold locally, on K. -/
@[expose] public section

open MeasureTheory Set Metric
open scoped Pointwise
namespace BorelEquidecomposition
variable {G X : Type*} [Group G] [DecidableEq G] [MulAction G X] [MetricSpace X]

theorem local_speed {S : Finset G} {K : Set X} {o : X} {r c : ℝ} (hc : 0 ≤ c)
    (speed : ∀ s ∈ S, ∀ x ∈ K, dist (s • x) o ≤ dist x o + c)
    (n : ℕ) (inside : closedBall o (r + n*c) ⊆ K) :
    Compression.reach S n (closedBall o r) ⊆ closedBall o (r + n*c) := by
  induction n with
  | zero => simp [Compression.reach]
  | succ n ih =>
    have le : r + n*c ≤ r + (↑(n+1 : ℕ):ℝ)*c := by rw [Nat.cast_succ]; linarith
    have stay := (closedBall_subset_closedBall le).trans inside
    rw [Compression.reach_add]
    intro y hy
    obtain ⟨s,hs,x,hx,rfl⟩ := mem_smul.mp hy
    have hx' := ih stay hx
    change s ∈ (insert (1:G) S)^(1:ℕ) at hs
    rw [pow_one] at hs
    rcases Finset.mem_insert.mp hs with rfl|hs
    · rw [one_smul]
      exact closedBall_subset_closedBall le hx'
    rw [mem_closedBall,Nat.cast_succ]
    linarith [mem_closedBall.mp hx',speed s hs x (stay hx')]

variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [ContinuousConstSMul G X] {μ : Measure X} [μ.WeaklyRegular]
  [SMulInvariantMeasure G X μ]

/-- One cover, a local displacement gap, enough space for the flow,
and disjoint images of the output ball suffice at any single scale. -/
theorem local_packing {S R : Finset G} {K P U : Set X} {o : X}
    {r c η : ℝ} {k : ℕ} (hc : 0 ≤ c) (hη : 0 < η)
    (speed : ∀ s ∈ S, ∀ x ∈ K, dist (s • x) o ≤ dist x o + c)
    (inside : closedBall o (r + ↑(k * Compression.capacity S η) * c) ⊆ K)
    (hK : IsCompact K) (hs : ∀ g ∈ S, g⁻¹ ∈ S) (gap : TvGap S K μ η)
    (hr : R.Nonempty) (cover : P ⊆ (R : Set G) • closedBall o r)
    (small : R.card ≤ 2^k * Compression.capacity S η) (v : ℕ → G)
    (target : ∀ j < Compression.capacity S η,
      ∀ x ∈ closedBall o (r + ↑(k * Compression.capacity S η) * c), v j • x ∈ U)
    (sep : ∀ i < Compression.capacity S η, ∀ j < Compression.capacity S η,
      ∀ x ∈ closedBall o (r + ↑(k * Compression.capacity S η) * c),
      ∀ y ∈ closedBall o (r + ↑(k * Compression.capacity S η) * c),
      v i • x = v j • y → i = j) :
    ∃ F : Finset G, Absorbs μ F P U := by
  let C := Compression.capacity S η
  let V := (Finset.range C).image v
  let W := (insert 1 S)^(k*C)
  let L := V * (W * R⁻¹)
  let F := S ∪ R ∪ V ∪ L
  have sS : S ⊆ F := by unfold F; grind
  have sR : R ⊆ F := by unfold F; grind
  have sV : V ⊆ F := by unfold F; grind
  have sL : L ⊆ F := Finset.subset_union_right
  refine ⟨F,?_⟩
  intro Y hY hn hy
  have hi : ∀ g ∈ S, ∀ x ∈ Y, g • x ∈ Y :=
    fun g hg x hx => (hy g (sS hg) x).mpr hx
  obtain ⟨H,mH,bH,_,div⟩ := local_divergence hη hK hY hn hs
    (fun g _ => measurePreserving_smul g μ) hi
    (fun _ hz hz' hn' => gap.testGap hη hs hz hz' hn')
  let D := closedBall o r
  have src : P ∩ Y ⊆ (R : Set G) • (D ∩ Y) := by
    intro x hx
    obtain ⟨g,hg,y,hd,rfl⟩ := mem_smul.mp (cover hx.1)
    exact mem_smul.mpr ⟨g,hg,y,⟨hd,(hy g (sR hg) y).mp hx.2⟩,rfl⟩
  have first := foldCover R hr (measurableSet_closedBall.inter hY) src 1
  have reach := local_speed hc speed _ inside
  obtain ⟨f,w,hf,_,inj,mf,mv⟩ := Compression.compressInvariant hi H mH bH div k
    (reach.trans inside)
  let D' := Compression.reach S (k*C) D
  have middle : Copies W (D ∩ Y) (D' ∩ Y) (2^k*C) C :=
    ⟨f,hf,inj,fun x hx => ⟨(mf hx).1,(mf hx).2,w x,mv x hx⟩⟩
  have hv : ∀ j < C, v j ∈ V :=
    fun j hj => Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hj,rfl⟩
  have last : Copies V (D' ∩ Y) (U ∩ Y) C 1 := packCopies v hv
    (fun i hi x hx => ⟨target i hi x (reach hx.1), (hy _ (sV (hv i hi)) x).mpr hx.2⟩)
    (fun i hi j hj x hx y hy' => sep i hi j hj x (reach hx.1) y (reach hy'.1))
  have lim : R.card * 1 ≤ 2^k*C := by simpa using small
  obtain ⟨u,hu,mu,iu⟩ := ((first.trans (middle.restrict lim)).trans last).unlabel
  exact ⟨u,hu.enlarge sL,mu,iu⟩
end BorelEquidecomposition
