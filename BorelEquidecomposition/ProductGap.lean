module

public import BorelEquidecomposition.ProductGapFields
public import BorelEquidecomposition.Split
public import BorelEquidecomposition.NullFirst

/-!
# Passing from dimension d to d+1

There are two copies of the original list of motions. In the first
coordinate system, Fubini gives null sections except over a null set
of first coordinates. If this exceptional cylinder carries at least
half the probability, switching coordinates puts it inside a cylinder
whose every section is null. The second copy then gives displacement.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped Pointwise Classical
namespace BorelEquidecomposition.Euclidean
open ProductGap

variable {d : ℕ} {S : Finset (Direct d)} {η : ℝ}

private lemma exceptional_null {Z : Set (Rn (d+1))} (hn : volume Z = 0) :
    ∃ A : Set ℝ, MeasurableSet A ∧ volume A = 0 ∧
      ∀ t ∉ A, volume (Prod.mk t ⁻¹' (split d '' Z)) = 0 := by
  have h : ((volume : Measure ℝ).prod (volume : Measure (Rn d))) (split d '' Z) = 0 := by
    change volume (split d '' Z) = 0
    rw [← (split_preserving d).measure_preimage_emb (split d).measurableEmbedding,
      preimage_image_eq _ (split d).injective, hn]
  have h' : ∀ᵐ t : ℝ ∂volume, volume (Prod.mk t ⁻¹' (split d '' Z)) = 0 := by
    have hh : ∀ᵐ p ∂(volume : Measure ℝ).prod (volume : Measure (Rn d)),
        p ∉ split d '' Z := by
      rw [ae_iff]
      simpa only [not_not, ofPred_mem_eq] using h
    simpa [ae_iff, preimage] using Measure.ae_ae_of_ae_prod hh
  obtain ⟨A, sub, ma, na⟩ := exists_measurable_superset_of_null (ae_iff.mp h')
  exact ⟨A, ma, na, fun t ht => by_contra fun hx => ht (sub hx)⟩

private def vertical (d : ℕ) (g : Direct d) := lift d g⁻¹

private def horizontal (d : ℕ) [NeZero d] (g : Direct d) :=
  swapEnds d * lift d g⁻¹ * (swapEnds d)⁻¹

private lemma vertical_gap (hp : 0 < η) (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hg : TvGap S univ (volume : Measure (Rn d)) η)
    (μ : Measure (Rn (d+1))) [IsProbabilityMeasure μ]
    {Z : Set (Rn (d+1))} (mz : MeasurableSet Z) (hz : μ Zᶜ = 0)
    (iz : Invariant (S.image (vertical d)) Z)
    {A : Set ℝ} (ma : MeasurableSet A)
    (hn : ∀ t ∉ A, volume (Prod.mk t ⁻¹' (split d '' Z)) = 0)
    (hm : μ.real {x : Rn (d+1) | (split d x).1 ∈ A} ≤ 1/2) :
    ∃ g ∈ S, Bound S (4/η) ≤
      (μ.toSignedMeasure - (μ.map (vertical d g • ·)).toSignedMeasure).totalVariation.real univ := by
  let T := {x : Rn (d+1) | (split d x).1 ∈ A}
  have mt : MeasurableSet T := ((continuous_split d).fst.measurable ma)
  have hmass : 1/2 ≤ μ.real (Z \ T) := by
    have hz₁ := measureReal_compl (μ := μ) mz
    have hz₀ : μ.real Zᶜ = 0 := by rw [measureReal_def, hz, ENNReal.toReal_zero]
    rw [probReal_univ, hz₀] at hz₁
    have e := measureReal_sdiff_add_inter (μ := μ) (s := Z) mt
    have hi : μ.real (Z ∩ T) ≤ μ.real T := measureReal_mono inter_subset_right
    linarith only [hz₁, e, hi, hm]
  refine transfer hp hs hg μ (split d) (continuous_split d) (vertical d)
    (fun g => split_lift d g⁻¹) (mz.diff mt) hmass ?_ ?_
  · intro g hg' x
    change (vertical d g • x ∈ Z ∧ (split d (vertical d g • x)).1 ∉ A) ↔
      (x ∈ Z ∧ (split d x).1 ∉ A)
    rw [iz (vertical d g) (Finset.mem_image.mpr ⟨g,hg',rfl⟩), vertical, split_lift]
  · intro t
    by_cases ht : t ∈ A
    · refine measure_mono_null (t := ∅) ?_ (measure_empty (μ := volume))
      rintro y ⟨x, hx, e⟩
      exact (hx.2 (show (split d x).1 ∈ A by rw [e]; exact ht)).elim
    exact measure_mono_null (preimage_mono (image_mono sdiff_subset)) (hn t ht)


private lemma horizontal_gap [NeZero d] (hp : 0 < η) (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hg : TvGap S univ (volume : Measure (Rn d)) η)
    (μ : Measure (Rn (d+1))) [IsProbabilityMeasure μ]
    {A : Set ℝ} (ma : MeasurableSet A) (na : volume A = 0)
    (hm : 1/2 ≤ μ.real {x : Rn (d+1) | (split d x).1 ∈ A}) :
    ∃ g ∈ S, Bound S (4/η) ≤
      (μ.toSignedMeasure - (μ.map (horizontal d g • ·)).toSignedMeasure).totalVariation.real univ := by
  let e (x : Rn (d+1)) := split d ((swapEnds d)⁻¹ • x)
  have he : Continuous e := (continuous_split d).comp (continuous_const_smul _)
  have hv (g : Direct d) (x : Rn (d+1)) :
      e (horizontal d g • x) = ((e x).1, g⁻¹ • (e x).2) := by
    simp only [e, horizontal, mul_smul, inv_smul_smul, split_lift]
  have mA : MeasurableSet {y : Rn d | y 0 ∈ A} :=
    (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) 0).measurable ma
  obtain ⟨B, sub, mb, nb, ib⟩ := saturate volume S mA (null_first d ma na)
  let Y := {x : Rn (d+1) | (e x).2 ∈ B}
  have my : MeasurableSet Y := he.snd.measurable mb
  have hm' : 1/2 ≤ μ.real Y := by
    refine hm.trans (measureReal_mono ?_)
    intro x hx
    apply sub
    change (split d ((swapEnds d)⁻¹ • x)).2 0 ∈ A
    rw [← swap_first, smul_inv_smul]
    exact hx
  refine transfer hp hs hg μ e he (horizontal d) hv my hm' ?_ ?_
  · intro g hg' x
    change (e (horizontal d g • x)).2 ∈ B ↔ (e x).2 ∈ B
    rw [hv]
    exact ib _ (hs _ hg') _
  intro t
  refine measure_mono_null ?_ nb
  rintro y ⟨x, hx, hxy⟩
  change (e x).2 ∈ B at hx
  rwa [hxy] at hx

/-- A singular displacement gap in dimension d gives one in dimension
d+1. The new finite list consists of two copies of the symmetric list,
acting on different coordinate subspaces. -/
theorem gap_succ (d : ℕ) [NeZero d]
    (h : FixedGap (Direct d) (volume : Measure (Rn d))) :
    FixedGap (Direct (d+1)) (volume : Measure (Rn (d+1))) := by
  obtain ⟨R, hr, η, hp, gap⟩ := h
  let S := R ∪ R⁻¹
  have hs : ∀ g ∈ S, g⁻¹ ∈ S := by
    intro g hg
    rcases Finset.mem_union.mp hg with h | h
    · exact Finset.mem_union_right _ (Finset.mem_inv.mpr ⟨g,h,rfl⟩)
    obtain ⟨g,hrg,rfl⟩ := Finset.mem_inv.mp h
    rw [inv_inv]
    exact Finset.mem_union_left _ hrg
  have hg : TvGap S univ (volume : Measure (Rn d)) η := by
    intro μ hμ hsing hu
    obtain ⟨g, h, ht⟩ := gap μ hsing hu
    exact ⟨g, Finset.mem_union_left _ h, ht⟩
  have sn : S.Nonempty := hr.mono Finset.subset_union_left
  refine ⟨S.image (vertical d) ∪ S.image (horizontal d),
    (sn.image _).mono Finset.subset_union_left, Bound S (4/η), bound_pos _ (by positivity), ?_⟩
  intro μ hμ hsing _
  obtain ⟨D, md, nd, hd⟩ := hsing
  obtain ⟨Z, sub, mz, nz, iz⟩ := saturate volume (S.image (vertical d)) md.compl hd
  have hz : μ Zᶜ = 0 :=
    measure_mono_null ((compl_subset_compl.mpr sub).trans (compl_compl D).subset) nd
  obtain ⟨A, ma, na, hn⟩ := exceptional_null nz
  rcases le_total (μ.real {x | (split d x).1 ∈ A}) (1/2) with hm | hm
  · obtain ⟨g, hgs, htv⟩ := vertical_gap hp hs hg μ mz hz iz ma hn hm
    exact ⟨vertical d g, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨g,hgs,rfl⟩), htv⟩
  obtain ⟨g, hgs, htv⟩ := horizontal_gap hp hs hg μ ma na hm
  exact ⟨horizontal d g, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨g,hgs,rfl⟩), htv⟩

end BorelEquidecomposition.Euclidean
