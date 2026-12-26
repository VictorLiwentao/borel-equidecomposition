module

public import BorelEquidecomposition.HarmonicDimension
public import BorelEquidecomposition.HarmonicEnergy
public import BorelEquidecomposition.HarmonicLow

/-!
# From eventual displacement to a spherical spectral gap

The rotations for the finitely many low degrees can simply be adjoined to
the rotations witnessing displacement on all sufficiently high degrees.
The resulting sum counts each rotation only once.
-/

@[expose] public section
noncomputable section
open MeasureTheory

namespace BorelEquidecomposition.Angular.Harmonic

theorem energyGap_of_eventual_displacement (N : ℕ) (S : Finset K)
    (h : ∀ n ≥ N, ∀ f ∈ H n, 0 < pair f f →
      (∀ k ∈ S, pair (f - move k f) (f - move k f) ≤ (1/10000) * pair f f) → False) :
    ∃ Q : Finset Rot, EnergyGap Q (1/100) := by
  classical
  obtain ⟨Q,hQ⟩ := low_layers N
  let T := Q ∪ S.image spin
  refine ⟨T, LayerGap.energyGap ?_⟩
  intro n f hf
  rw [show (1/100:ℝ)^2 = 1/10000 by norm_num]
  let cost := fun g : Rot ↦ pair (f - pull g.val.val.linearIsometryEquiv f)
    (f - pull g.val.val.linearIsometryEquiv f)
  have hc (g) : 0 ≤ cost g := pair_nonneg _
  change _ ≤ ∑ g ∈ T, cost g
  by_cases hn : n < N
  · exact (hQ n hn f hf).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_union_left) (fun g _ _ ↦ hc g))
  by_contra! he
  have hp : 0 < pair f f := by
    have hz := Finset.sum_nonneg (s := T) (fun g _ ↦ hc g)
    linarith
  apply h n (Nat.le_of_not_gt hn) f hf hp
  intro k hk
  have hmem : spin k ∈ T := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hk)
  exact (Finset.single_le_sum (fun g _ ↦ hc g) hmem).trans he.le

end BorelEquidecomposition.Angular.Harmonic
