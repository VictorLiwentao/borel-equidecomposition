module

public import BorelEquidecomposition.ProductGapIntegral
public import BorelEquidecomposition.Euclidean

/-!
# Continuous separation on sections and Borel gluing

Only compact subsets of the singular support need be considered. A
strict divergence witness for one compact section works on a whole
neighborhood of that section. The gluing rule depends only on the
coordinate left fixed by the lifted motions.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped Classical

namespace BorelEquidecomposition.ProductGap

variable {d : ℕ} {S : Finset (Direct d)} {η : ℝ}

lemma local_section {C : Set (ℝ × Rn d)} (kc : IsCompact C)
    (hn : ∀ t : ℝ, volume (Prod.mk t ⁻¹' C) = 0) (hp : 0 < η)
    (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hg : TvGap S univ (volume : Measure (Rn d)) η) (t : ℝ) :
    ∃ (V : Set ℝ) (b : Direct d → Rn d → ℝ), IsOpen V ∧ t ∈ V ∧
      (∀ g, Continuous (b g)) ∧ (∀ g y, b g y ∈ Icc 0 (4/η)) ∧
      ∀ p ∈ C, p.1 ∈ V → 1 < ∑ g ∈ S, (b g p.2 - b g (g⁻¹ • p.2)) := by
  have k : IsCompact (Prod.mk t ⁻¹' C) := by
    have he : Prod.mk t ⁻¹' C = Prod.snd '' (C ∩ {p | p.1 = t}) := by
      ext x
      constructor
      · exact fun h => ⟨(t,x), ⟨h,rfl⟩,rfl⟩
      rintro ⟨⟨u,y⟩, ⟨hu,he⟩, rfl⟩
      change u = t at he
      subst u
      exact hu
    rw [he]
    exact (kc.inter_right (isClosed_eq continuous_fst continuous_const)).image continuous_snd
  obtain ⟨b, mb, bb, db⟩ := continuous_field_of_gap hp k
    (hg.testGap hp hs (subset_univ _) k (hn t))
  let D (p : ℝ × Rn d) := ∑ g ∈ S, (b g p.2 - b g (g⁻¹ • p.2))
  have md : Continuous D := by
    apply continuous_finsetSum
    intro g _
    exact ((mb g).comp continuous_snd).sub
      ((mb g).comp ((continuous_const_smul g⁻¹).comp continuous_snd))
  let B := C ∩ {p | D p ≤ 1}
  have kb : IsCompact B := kc.inter_right (isClosed_le md continuous_const)
  refine ⟨(Prod.fst '' B)ᶜ, b, (kb.image continuous_fst).isClosed.isOpen_compl, ?_, mb, bb, ?_⟩
  · rintro ⟨⟨u,y⟩, ⟨hu,hle⟩, he⟩
    change u = t at he
    subst u
    exact (db y hu).not_ge hle
  intro p hpc hpv
  exact lt_of_not_ge fun h => hpv ⟨p, ⟨hpc,h⟩, rfl⟩

lemma glue {C : Set (ℝ × Rn d)} (hp : 0 < η)
    (V : ℝ → Set ℝ) (b : ℝ → Direct d → Rn d → ℝ)
    (hv : ∀ t, IsOpen (V t)) (mb : ∀ t g, Continuous (b t g))
    (bb : ∀ t g y, b t g y ∈ Icc 0 (4/η))
    (db : ∀ t, ∀ p ∈ C, p.1 ∈ V t →
      1 < ∑ g ∈ S, (b t g p.2 - b t g (g⁻¹ • p.2))) (T : Finset ℝ) :
    ∃ f : Direct d → ℝ × Rn d → ℝ, (∀ g, Measurable (f g)) ∧
      (∀ g p, f g p ∈ Icc 0 (4/η)) ∧
      ∀ p ∈ C, p.1 ∈ ⋃ t ∈ T, V t →
        1 < ∑ g ∈ S, (f g p - f g (p.1, g⁻¹ • p.2)) := by
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨fun _ _ => 0, fun _ => measurable_const, fun _ _ => ⟨le_rfl, by positivity⟩, ?_⟩
    simp
  | @insert t T _ ih =>
    obtain ⟨f, mf, bf, df⟩ := ih
    refine ⟨fun g p => if p.1 ∈ V t then b t g p.2 else f g p,
      fun g => Measurable.ite ((hv t).measurableSet.preimage measurable_fst)
        ((mb t g).measurable.comp measurable_snd) (mf g), ?_, ?_⟩
    · intro g p
      dsimp only
      split
      · exact bb t g _
      exact bf g _
    intro p hpc hu
    by_cases h : p.1 ∈ V t
    · simpa only [ite_eq_left h] using db t p hpc h
    have ht : p.1 ∈ ⋃ t ∈ T, V t := by
      obtain ⟨r,hr,hr'⟩ := mem_iUnion₂.mp hu
      exact mem_iUnion₂.mpr ⟨r, (Finset.mem_insert.mp hr).resolve_left
        (fun e => h (e ▸ hr')), hr'⟩
    simpa only [ite_eq_right h] using df p hpc ht


/-- Lift a gap to any product coordinates in which the probability
charges a large invariant set with null vertical sections. -/
theorem transfer (hp : 0 < η) (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hg : TvGap S univ (volume : Measure (Rn d)) η)
    (μ : Measure (Rn (d+1))) [IsProbabilityMeasure μ]
    (e : Rn (d+1) → ℝ × Rn d) (he : Continuous e)
    (v : Direct d → Direct (d+1)) (hv : ∀ g x, e (v g • x) = ((e x).1, g⁻¹ • (e x).2))
    {Y : Set (Rn (d+1))} (hy : MeasurableSet Y) (hm : 1/2 ≤ μ.real Y)
    (hi : ∀ g ∈ S, ∀ x : Rn (d+1), v g • x ∈ Y ↔ x ∈ Y)
    (hn : ∀ t : ℝ, volume (Prod.mk t ⁻¹' (e '' Y)) = 0) :
    ∃ g ∈ S, Bound S (4/η) ≤
      (μ.toSignedMeasure - (μ.map (v g • ·)).toSignedMeasure).totalVariation.real univ := by
  refine field_forces_gap μ (by positivity) hy hm hi ?_
  intro C hc kc
  have kn : ∀ t : ℝ, volume (Prod.mk t ⁻¹' (e '' C)) = 0 :=
    fun t => measure_mono_null (preimage_mono (image_mono hc)) (hn t)
  choose V b hV ht mb bb db using local_section (kc.image he) kn hp hs hg
  obtain ⟨T,hT⟩ := ((kc.image he).image continuous_fst).elim_finite_subcover V hV
    (fun t _ => mem_iUnion.mpr ⟨t,ht t⟩)
  obtain ⟨f,mf,bf,df⟩ := glue hp V b hV mb bb db T
  refine ⟨fun g x => f g (e x), fun g => (mf g).comp he.measurable, fun g x => bf g _, ?_⟩
  intro x hx
  have hxe := mem_image_of_mem e hx
  simp only [hv]
  exact df (e x) hxe (hT (mem_image_of_mem Prod.fst hxe))

end BorelEquidecomposition.ProductGap
