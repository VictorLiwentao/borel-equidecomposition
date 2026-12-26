module

public import BorelEquidecomposition.Uniform

/-! The class of domains and the consequences of the uniform theorem.
In particular the "only if" part uses no matching or spectral hypotheses. -/
@[expose] public section

namespace BorelEquidecomposition
open MeasureTheory Set
open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X]
  {W T : Finset G} {A B P : Set X}

theorem motions_mono (ht : T ⊆ W) (ha : A ⊆ B) : motions T A ⊆ motions W B := by
  rintro _ ⟨t,h,x,hx,rfl⟩
  exact ⟨t,ht h,x,ha hx,rfl⟩

theorem motions_mul [DecidableEq G] (T W : Finset G) (A : Set X) :
    motions T (motions W A) ⊆ motions (T * W) A := by
  rintro _ ⟨t,ht,_,⟨w,hw,x,hx,rfl⟩,rfl⟩
  exact ⟨t*w,Finset.mem_mul.mpr ⟨t,ht,w,hw,rfl⟩,x,hx,mul_smul _ _ _⟩

variable [MetricSpace X] [ContinuousConstSMul G X]

/-- Class C in the manuscript. -/
def Domain (G : Type*) [Group G] [MulAction G X] (A : Set X) : Prop :=
  IsCompact (closure A) ∧ ∃ T : Finset G, (interior (motions T A)).Nonempty

theorem domain_of_interior (G : Type*) [Group G] [MulAction G X]
    (hc : IsCompact (closure A)) (hi : (interior A).Nonempty) : Domain G A := by
  refine ⟨hc,{1}, hi.mono (interior_mono ?_)⟩
  exact fun x hx => ⟨1,Finset.mem_singleton_self _,x,hx,one_smul G x⟩

variable [MeasurableSpace X] {μ : Measure X}

/-- Necessity in Theorem A. No transitivity assumption is needed. -/
theorem Partition.necessary [MeasurableConstSMul G X] (μ : Measure X)
    [SMulInvariantMeasure G X μ] (h : Partition W A B) (ha : Domain G A) :
    Domain G B ∧ μ A = μ B := by
  classical
  refine ⟨?_, h.volume μ⟩
  obtain ⟨D,_,_,hd,_,he⟩ := h
  obtain ⟨hc,T,ht⟩ := ha
  have ab : A ⊆ motions W⁻¹ B := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hd.symm ▸ hx : x ∈ ⋃ i, D i)
    have hb : (i : G) • x ∈ B := he ▸ mem_iUnion.mpr ⟨i,mem_smul_set.mpr ⟨x,hi,rfl⟩⟩
    exact ⟨(i : G)⁻¹,Finset.mem_inv.mpr ⟨_,i.2,rfl⟩,_,hb,inv_smul_smul _ _⟩
  have ba : B ⊆ motions W (closure A) := by
    rw [← he]
    refine iUnion_subset fun i x hx => ?_
    obtain ⟨y,hy,rfl⟩ := mem_smul_set.mp hx
    exact ⟨i,i.2,y,subset_closure (hd ▸ mem_iUnion.mpr ⟨i,hy⟩),rfl⟩
  have hu : IsCompact (motions W (closure A)) := by
    rw [motions_eq_biUnion]
    exact W.isCompact_biUnion fun w _ => hc.smul w
  exact ⟨hu.of_isClosed_subset isClosed_closure (closure_minimal ba hu.isClosed),T * W⁻¹,
    ht.mono (interior_mono ((motions_mono (T := T) (Subset.refl _) ab).trans
      (motions_mul T W⁻¹ B)))⟩

variable [MulAction.IsPretransitive G X]

omit [MeasurableSpace X] in
theorem Domain.cover (ha : Domain G A) (hp : IsCompact P) :
    ∃ T : Finset G, P ⊆ motions T A := by
  obtain ⟨T,ht⟩ := ha.2
  exact compact_cover_of_open (A := A) (T := T) hp isOpen_interior ht interior_subset

theorem uniformBalls_of_uniform (h : UniformConclusion G μ) : UniformBalls G μ := by
  intro P ρ hp hi hρ
  obtain ⟨T,ht⟩ := uniform_ball_cover G hp hρ
  obtain ⟨W,hw⟩ := h P T hp hi
  have cov : ∀ D ⊆ P, (∃ a, Metric.ball a ρ ⊆ D) → P ⊆ motions T D := by
    rintro D hd ⟨a,ha⟩
    exact (ht a (hd (ha (Metric.mem_ball_self hρ)))).trans
      (motions_mono (Subset.refl _) ha)
  exact ⟨W,fun A B ha hb ap bp a b => hw A B ha hb ap bp (cov A ap a) (cov B bp b)⟩

/-- The classification theorem follows from the uniform theorem. -/
theorem classification_of_uniform [WeaklyLocallyCompactSpace X] [MeasurableConstSMul G X]
    [SMulInvariantMeasure G X μ] (h : UniformConclusion G μ)
    (dA : Domain G A) (ha : MeasurableSet A) (hb : MeasurableSet B) :
    (∃ W : Finset G, Partition W A B) ↔ Domain G B ∧ μ A = μ B := by
  classical
  constructor
  · rintro ⟨W,hw⟩
    exact hw.necessary μ dA
  rintro ⟨dB,eq⟩
  obtain ⟨P,hp,hAB⟩ := exists_compact_superset (dA.1.union dB.1)
  have ap : A ⊆ interior P := subset_closure.trans (subset_union_left.trans hAB)
  have bp : B ⊆ interior P := subset_closure.trans (subset_union_right.trans hAB)
  obtain ⟨T,ht⟩ := dA.cover hp
  obtain ⟨V,hv⟩ := dB.cover hp
  obtain ⟨_,x,hx⟩ := dA.2
  obtain ⟨_,_,a,ha',_⟩ := interior_subset hx
  obtain ⟨W,hw⟩ := h P (T ∪ V) hp ⟨a,ap ha'⟩
  exact ⟨W,hw A B ha hb (ap.trans interior_subset) (bp.trans interior_subset)
    (ht.trans (motions_mono Finset.subset_union_left (Subset.refl A)))
    (hv.trans (motions_mono Finset.subset_union_right (Subset.refl B))) eq⟩

end BorelEquidecomposition
