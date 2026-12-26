module

public import BorelEquidecomposition.MatchStep
public import BorelEquidecomposition.MatchEnd
public import BorelEquidecomposition.Augment

/-! The measurable matching theorem for finite motion graphs.

Expansion in both directions gives a short augmenting layer. A Borel
rerouting confined to that layer spends at most the drop in a square-root
potential. A partial matching minimal under all such edits is conull. -/
@[expose] public section

namespace BorelEquidecomposition
open MeasureTheory Set
variable (G : Type*) {X : Type*} [Group G] [MulAction G X]
  [MeasurableSpace X] [MeasurableConstSMul G X] [MeasurableEq X]
  (μ : Measure X) [SMulInvariantMeasure G X μ]

/-- No geometric, spectral or matching hypothesis. -/
theorem matchingPrinciple : MatchingPrinciple G μ := by
  intro W A B hs ha hb _ fa eq ab ba
  apply PM.finish ha hb fa eq
  intro M hl
  obtain ⟨n,hp,cost⟩ := M.step hs ha hb fa eq ab ba hl
  obtain ⟨N,hn,he⟩ := M.augment ha hb fa n hp
  exact ⟨N,hn,he.mono (cost _ measureReal_nonneg hn.le)⟩

end BorelEquidecomposition
