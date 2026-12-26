module

public import BorelEquidecomposition.Reduction
public import BorelEquidecomposition.Completion

/-! Borel improvement of a matching with pieces measurable for the completion.
This route uses no expansion or measurable matching principle. -/
@[expose] public section

open MeasureTheory Set
open scoped Pointwise
namespace BorelEquidecomposition

section
variable {G E : Type*} [Group G] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MulAction G E] [IsIsometricSMul G E]
  [MulAction.IsPretransitive G E] [FaithfulSMul G E] [MeasurableSpace E]
  [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] [SMulInvariantMeasure G E μ]

/-- An individual conull matching can be upgraded directly. -/
theorem exact_of_conull (hn : Normalizes (E := E) G) (hg : FixedGap G μ)
    {A B : Set E} {W : Finset G} (ha : MeasurableSet A) (hb : MeasurableSet B)
    (da : Domain G A) (db : Domain G B) (match₀ : ConullMatch μ W A B) :
    ∃ V : Finset G, Partition V A B := by
  classical
  let : ProperSpace E := FiniteDimensional.proper_real E
  obtain ⟨P,hp,hAB⟩ := exists_compact_superset (da.1.union db.1)
  have ap : A ⊆ interior P := subset_closure.trans (subset_union_left.trans hAB)
  have bp : B ⊆ interior P := subset_closure.trans (subset_union_right.trans hAB)
  obtain ⟨T,ht⟩ := da.cover hp
  obtain ⟨V,hv⟩ := db.cover hp
  obtain ⟨_,x,hx⟩ := da.2
  obtain ⟨_,_,a,ha',_⟩ := interior_subset hx
  obtain ⟨U,uo,un,us,sep⟩ := disjoint_open (T ∪ V) (P := P)
    ⟨a,ap ha'⟩ isometry_coincidence_empty
  obtain ⟨F,hF⟩ := absorption_of_smallGap (hg.small hn) P U hp uo un
  exact ⟨_,(repair ha hb (ap.trans interior_subset) (bp.trans interior_subset)
    (ht.trans (motions_mono Finset.subset_union_left (Subset.refl A)))
    (hv.trans (motions_mono Finset.subset_union_right (Subset.refl B)))
    us sep hF match₀).partition ha⟩

end

namespace Euclidean
variable {d : ℕ}

/-- In the presence of a displacement gap the completion adds no new
equidecompositions between these domains. -/
theorem upgrade (hd : 3 ≤ d) (hg : FixedGap (Direct d) (volume : Measure (Rn d)))
    {A B : Set (Rn d)} (ha : MeasurableSet A) (hb : MeasurableSet B)
    (da : Domain (Direct d) A) (db : Domain (Direct d) B) :
    (∃ W : Finset (Direct d), CompletionPartition volume W A B) ↔
      ∃ W : Finset (Direct d), Partition W A B := by
  have : NeZero d := ⟨by omega⟩
  constructor
  · rintro ⟨W,hw⟩
    exact exact_of_conull conjugate_dilation hg ha hb da db hw.conull
  · rintro ⟨W,D,hD,other⟩
    exact ⟨W,D,fun i => (hD i).nullMeasurableSet,other⟩

/-- Nonuniform route to Theorem 1.1. The two inputs beyond the data
of the problem are a fixed TV gap and a completed-measure partition. -/
theorem of_measurable_partition (hd : 3 ≤ d)
    (hg : FixedGap (Direct d) (volume : Measure (Rn d)))
    {A B : Set (Rn d)} (ha : MeasurableSet A) (hb : MeasurableSet B)
    (a : Bornology.IsBounded A) (b : Bornology.IsBounded B)
    (oa : (interior A).Nonempty) (ob : (interior B).Nonempty)
    (hm : ∃ W : Finset (Direct d), CompletionPartition volume W A B) :
    ∃ W : Finset (Direct d), Partition W A B :=
  (upgrade hd hg ha hb (domain_of_interior _ a.isCompact_closure oa)
    (domain_of_interior _ b.isCompact_closure ob)).mp hm

end Euclidean
end BorelEquidecomposition
