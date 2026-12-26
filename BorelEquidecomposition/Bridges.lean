module

public import BorelEquidecomposition.Upgrade

/-! Alternative entry points for proving the outstanding hypotheses. -/
@[expose] public section

open Set MeasureTheory
namespace BorelEquidecomposition

theorem Centres.Inputs.fixedGap {G X Ω : Type*} [Group G] [MetricSpace X]
    [MulAction G X] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Ω]
    {m : Measure X} {o : X} {σ : ProbabilityMeasure Ω} {q : ℕ} {κ r : ℝ}
    (d : Centres.Inputs G m o σ q κ r) (hq : 0 < q) (hκ : 0 < κ) : FixedGap G m := by
  classical
  have hn : d.Q.Nonempty := Finset.card_pos.mp (d.card_Q.trans_gt hq)
  exact ⟨d.Q ∪ d.R,hn.mono Finset.subset_union_left,κ^2 / (3*q),by positivity,
    d.gap hq hκ univ⟩

/-- Expansion on one compact neighbourhood suffices for the full uniform reduction. -/
theorem Euclidean.uniform_of_one_domain {d : ℕ} (hd : 3 ≤ d)
    (hg : FixedGap (Direct d) (volume : Measure (Rn d)))
    {P : Set (Rn d)} (hp : IsCompact P) (hi : (interior P).Nonempty)
    (he : DomainExpansion (Direct d) volume P) :
    UniformConclusion (Direct d) (volume : Measure (Rn d)) :=
  Euclidean.uniform_of_inputs hd hg (he.all_compact hp hi)

/-- The original three-dimensional question. There are two remaining
analytic inputs. The compact expansion witness is fixed before A and B. -/
theorem Euclidean.three
    (gap : FixedGap (Direct 3) (volume : Measure (Rn 3)))
    (expansion : ∃ P : Set (Rn 3), IsCompact P ∧ (interior P).Nonempty ∧
      DomainExpansion (Direct 3) volume P)
    (A B : Set (Rn 3)) (ha : MeasurableSet A) (hb : MeasurableSet B)
    (ba : Bornology.IsBounded A) (bb : Bornology.IsBounded B)
    (oa : (interior A).Nonempty) (ob : (interior B).Nonempty)
    (eq : volume A = volume B) :
    ∃ W : Finset (Direct 3), Partition W A B := by
  obtain ⟨_,hp,hi,he⟩ := expansion
  exact (Euclidean.euclidean_of_inputs le_rfl gap (he.all_compact hp hi)).1
    A B ha hb ba bb oa ob eq

end BorelEquidecomposition
