module

public import BorelEquidecomposition.Classification
public import BorelEquidecomposition.Folding
public import BorelEquidecomposition.Threshold
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Ball packing and the conversion of a labelled comparison to absorption.
We use closed balls at every stage. The fold records the chosen ball, so
there is no disjointness requirement on the covering balls. -/
@[expose] public section

open MeasureTheory Set Metric
open scoped Pointwise
namespace BorelEquidecomposition

variable {G X : Type*} [Group G] [MulAction G X]

section
variable [MeasurableSpace X] {W : Finset G} {D U : Set X}
theorem Copies.unlabel (u : Copies W D U 1 1) : Injects W D U := by
  obtain ⟨f,hf,fi,fm⟩ := u
  have mem : ∀ x ∈ D, (x,(0:ℕ)) ∈ D ×ˢ Iio (1:ℕ) := fun _ hx => ⟨hx,Nat.one_pos⟩
  refine ⟨fun x => (f (x,0)).1, ⟨(hf.comp (measurable_id.prodMk measurable_const)).fst,
    fun x hx => (fm _ (mem x hx)).2.2⟩,fun x hx => (fm _ (mem x hx)).1,?_⟩
  intro x hx y hy e
  have ex := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (fm _ (mem x hx)).2.1)
  have ey := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (fm _ (mem y hy)).2.1)
  exact congrArg Prod.fst (fi (mem x hx) (mem y hy) (Prod.ext e (ex.trans ey.symm)))
end

section
variable (G) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
  [MulAction G E] [MulAction.IsPretransitive G E] [IsIsometricSMul G E]

/-- Place q disjoint copies of the same small ball in a nonempty open set. -/
theorem pack_balls {U : Set E} (ho : IsOpen U) (hu : U.Nonempty) (q : ℕ) :
    ∃ r : ℝ, 0 < r ∧ ∃ v : ℕ → G,
      (∀ i < q, ∀ x ∈ closedBall (0:E) r, v i • x ∈ U) ∧
      ∀ i < q, ∀ j < q, ∀ x ∈ closedBall (0:E) r, ∀ y ∈ closedBall (0:E) r,
        v i • x = v j • y → i = j := by
  obtain ⟨o,ho'⟩ := hu
  obtain ⟨ε,hε,hball⟩ := isOpen_iff.mp ho o ho'
  obtain ⟨u,hu⟩ := exists_norm_eq E (show (0:ℝ) ≤ 1 by norm_num)
  let r : ℝ := ε / (3 * (q:ℝ) + 2)
  have hr : 0 < r := by unfold r; positivity
  have eq : r * (3 * (q:ℝ) + 2) = ε := div_mul_cancel₀ _ (by positivity)
  let a (i : ℕ) := o + ((i:ℝ) * (3*r)) • u
  choose v hv using fun i => MulAction.exists_smul_eq G (0:E) (a i)
  have close (i : ℕ) (x : E) (hx : x ∈ closedBall (0:E) r) :
      dist (v i • x) (a i) ≤ r := by
    rw [← hv i]
    exact ((IsometryEquiv.constSMul (v i)).isometry.dist_eq x 0).le.trans hx
  refine ⟨r,hr,v,?_,?_⟩
  · intro i hi x hx
    apply hball
    apply lt_of_le_of_lt (dist_triangle _ (a i) _)
    have hi' : (i:ℝ) < q := by exact_mod_cast hi
    have d : dist (a i) o = i * (3*r) := by
      rw [dist_eq_norm]
      simp [a,norm_smul,hu,Real.norm_eq_abs,abs_of_nonneg hr.le]
    nlinarith [close i x hx]
  · have disj (i j : ℕ) (h : i < j) : 2*r < dist (a i) (a j) := by
      have hij : (i:ℝ) + 1 ≤ j := by exact_mod_cast h
      rw [dist_comm,dist_eq_norm]
      simp only [a,add_sub_add_left_eq_sub,← sub_smul,norm_smul,hu,mul_one,Real.norm_eq_abs]
      exact lt_of_lt_of_le (by nlinarith : 2*r < (j:ℝ) * (3*r) - i * (3*r)) (le_abs_self _)
    intro i _ j _ x hx y hy e
    have d : dist (a i) (a j) ≤ 2*r := by
      apply (dist_triangle _ (v i • x) _).trans
      rw [dist_comm (a i),two_mul]
      exact add_le_add (close i x hx) (e.symm ▸ close j y hy)
    exact le_antisymm (le_of_not_gt fun h => (disj j i h).not_ge (by rw [dist_comm]; exact d))
      (le_of_not_gt fun h => (disj i j h).not_ge d)

end

section
variable [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [ContinuousConstSMul G X]
  {μ : Measure X} [μ.WeaklyRegular] [SMulInvariantMeasure G X μ]

/-- The local test gap, a strict compression ratio, a cover at the chosen
scale and disjoint packing at the target together imply absorption.
The finite motion set, including the moves entering the invariance
requirement, is chosen before Y. -/
theorem absorption_of_packing [DecidableEq G]
    {P U D K : Set X} {S T R : Finset G} {η : ℝ} {k : ℕ}
    (hη : 0 < η) (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (gap : ∀ Z ⊆ K, IsCompact Z → μ Z = 0 → TestGap S Z η)
    (hD : MeasurableSet D) (hK : IsCompact K)
    (reach : Compression.reach S (k * Compression.capacity S η) D ⊆ K)
    (ht : T.Nonempty) (cover : K ⊆ (T : Set G) • D)
    (strict : T.card < 2^k) (hc : 0 < Compression.capacity S η)
    (hr : R.Nonempty) (source : P ⊆ (R : Set G) • D)
    (v : ℕ → G)
    (target : ∀ j < T.card * Compression.capacity S η, ∀ x ∈ D, v j • x ∈ U)
    (sep : ∀ i < T.card * Compression.capacity S η,
      ∀ j < T.card * Compression.capacity S η,
      ∀ x ∈ D, ∀ y ∈ D, v i • x = v j • y → i = j) :
    ∃ F : Finset G, Absorbs μ F P U := by
  let q := T.card * Compression.capacity S η
  let V := (Finset.range q).image v
  let W := (insert 1 (T⁻¹ * (insert 1 S)^(k * Compression.capacity S η)))^(R.card*1)
  let L := V * (W * R⁻¹)
  let F := S ∪ T ∪ R ∪ V ∪ L
  have sS : S ⊆ F := by unfold F; grind
  have sT : T ⊆ F := by unfold F; grind
  have sR : R ⊆ F := by unfold F; grind
  have sV : V ⊆ F := by unfold F; grind
  have sL : L ⊆ F := Finset.subset_union_right
  refine ⟨F,?_⟩
  intro Y hY hn hy
  have hi : ∀ g ∈ S, ∀ x ∈ Y, g • x ∈ Y :=
    fun g hg x hx => (hy g (sS hg) x).mpr hx
  obtain ⟨H,mH,bH,_,div⟩ := local_divergence hη hK hY hn hs
    (fun g _ => measurePreserving_smul g μ) hi gap
  have shr : Copies W (D ∩ Y) (D ∩ Y) (R.card*1) q :=
    foldCompress hD hY hi H mH bH div k reach T ht cover
      (fun g hg x => (hy g (sT hg) x).mp) strict hc _
  have src : P ∩ Y ⊆ (R : Set G) • (D ∩ Y) := by
    intro x hx
    obtain ⟨g,hg,y,hD',rfl⟩ := mem_smul.mp (source hx.1)
    exact mem_smul.mpr ⟨g,hg,y,⟨hD',(hy g (sR hg) y).mp hx.2⟩,rfl⟩
  have first := foldCover R hr (hD.inter hY) src 1
  have hv : ∀ i < q, v i ∈ V :=
    fun i i' => Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr i',rfl⟩
  have last : Copies V (D ∩ Y) (U ∩ Y) q 1 := packCopies v hv
    (fun i hi x hx => ⟨target i hi x hx.1, (hy _ (sV (hv i hi)) x).mpr hx.2⟩)
    (fun i hi j hj x hx y hy' => sep i hi j hj x hx.1 y hy'.1)
  obtain ⟨f,hf,mf,fi⟩ := ((first.trans shr).trans last).unlabel
  exact ⟨f,hf.enlarge sL,mf,fi⟩

end
end BorelEquidecomposition
