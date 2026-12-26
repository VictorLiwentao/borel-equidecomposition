module

public import BorelEquidecomposition.Euclidean

/-! A one-coordinate cylinder over a Lebesgue null set is null. -/
@[expose] public section
open MeasureTheory Set
namespace BorelEquidecomposition.Euclidean

theorem null_first (d : ℕ) [NeZero d] {A : Set ℝ} (_ha : MeasurableSet A)
    (h : volume A = 0) : volume {x : Rn d | x 0 ∈ A} = 0 :=
  ((Measure.quasiMeasurePreserving_eval (fun _ : Fin d => (volume : Measure ℝ)) 0).comp
    (PiLp.volume_preserving_ofLp (Fin d)).quasiMeasurePreserving).preimage_null h

end BorelEquidecomposition.Euclidean
