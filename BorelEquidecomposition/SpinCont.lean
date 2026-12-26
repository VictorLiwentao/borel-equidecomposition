module

public import BorelEquidecomposition.Action

/-! Continuity of matrix coefficients of the rotation representation. -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace BorelEquidecomposition.Angular.Harmonic

theorem cont_pair_move (v w : C(Ω,ℝ)) : Continuous (fun g => pair (move g v) w) := by
  have h : Continuous (Function.uncurry (fun (g : K) (x : Ω) => move g v x * w x)) :=
    (v.continuous.comp continuous_spin).mul (w.continuous.comp continuous_snd)
  simpa only [Measure.restrict_univ,pair_apply] using
    continuous_parametric_integral_of_continuous (μ := (σ : Measure Ω)) h isCompact_univ

end BorelEquidecomposition.Angular.Harmonic
