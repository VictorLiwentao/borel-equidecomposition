module

public import BorelEquidecomposition.Partial

/-!
# Expansion controls the unmatched mass

Until an unmatched right vertex becomes reachable on a set of positive
measure, the two alternating layers have measures differing by precisely
the unmatched mass on the left. If the right layer has not reached half
the space by round n, use forward growth in the first n rounds. Otherwise
use reverse growth of the complements in the last n rounds.
-/

@[expose] public section

open Set Function MeasureTheory
open scoped ENNReal

namespace BorelEquidecomposition.PM

variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
  {W : Finset G} {A B : Set X}

/-- A vertex outside the new right layer cannot be joined to a vertex of
the preceding left layer. -/
theorem reverse_neighbours (M : PM W A B) (hs : ∀ g ∈ W, g⁻¹ ∈ W) (i : ℕ) :
    A ∩ motions W (B \ M.V (i+1)) ⊆ A \ M.U i := by
  rintro x ⟨hx, g, hg, y, ⟨hy, hy'⟩, rfl⟩
  refine ⟨hx, fun h => hy' ?_⟩
  rw [M.V_succ]
  exact ⟨hy, g⁻¹, hs _ hg, g • y, h, inv_smul_smul _ _⟩

variable [MeasurableConstSMul G X] [MeasurableEq X] {μ : Measure X}
  [SMulInvariantMeasure G X μ]

/-- Pull back the matched part of any measurable right layer. The
unmatched left vertices are disjoint from that pullback. -/
theorem layer_mass (M : PM W A B) (fa : μ A ≠ ∞) (fb : μ B ≠ ∞)
    {i : ℕ} (hm : MeasurableSet (M.V i)) (hv : M.V i ⊆ B)
    (h : μ (M.V i \ M.R) = 0) :
    μ.real (M.U i) = M.loss μ + μ.real (M.V i) := by
  let D := M.D ∩ M.f ⁻¹' M.V i
  have hd : D ⊆ M.D := inter_subset_left
  have hmD : MeasurableSet D := M.md.inter (M.mf.measurable hm)
  have hdis : Disjoint (A \ M.D) D :=
    disjoint_left.mpr fun _ hx hy => hx.2 (hd hy)
  have heq : M.f '' D = M.V i ∩ M.R := by
    ext y
    constructor
    · rintro ⟨x, ⟨hx, hfx⟩, rfl⟩
      exact ⟨hfx, x, hx, rfl⟩
    · rintro ⟨hfx, x, hx, rfl⟩
      exact ⟨x, ⟨hx, hfx⟩, rfl⟩
  have hmass := M.mass μ hd hmD
  rw [heq] at hmass
  have hbalance := measureReal_sdiff_add_inter M.mR (measure_ne_top_of_subset hv fb)
  simp only [Measure.real, h, ENNReal.toReal_zero, zero_add, hmass] at hbalance
  change μ.real ((A \ M.D) ∪ D) = μ.real (A \ M.D) + μ.real (M.V i)
  rw [measureReal_union hdis hmD (measure_ne_top_of_subset sdiff_subset fa)
    (measure_ne_top_of_subset (hd.trans M.da) fa)]
  exact congrArg (μ.real (A \ M.D) + ·) hbalance

/-- Exponential decay of unmatched mass for a partial matching with
no positive-measure augmentation through round 2n. -/
theorem growth (M : PM W A B) (hs : ∀ g ∈ W, g⁻¹ ∈ W)
    (ha : MeasurableSet A) (hb : MeasurableSet B) (fa : μ A ≠ ∞) (eq : μ A = μ B)
    (ab : NeighbourExpansion μ W A B) (ba : NeighbourExpansion μ W B A)
    (n : ℕ) (h : ∀ i ≤ 2*n, μ (M.V i \ M.R) = 0) :
    (2 : ℝ)^n * M.loss μ ≤ μ.real A := by
  have fb : μ B ≠ ∞ := eq ▸ fa
  have heq : μ.real B = μ.real A := congrArg ENNReal.toReal eq.symm
  have hpos : 0 ≤ M.loss μ := measureReal_nonneg
  have bal (i : ℕ) (hi : i ≤ 2*n) :
      μ.real (M.U i) = M.loss μ + μ.real (M.V i) :=
    M.layer_mass fa fb (M.mV ha hb i) (M.V_sub i) (h i hi)
  have vmono {i j : ℕ} (hij : i ≤ j) : μ.real (M.V i) ≤ μ.real (M.V j) :=
    measureReal_mono (M.monoV hij) (measure_ne_top_of_subset (M.V_sub j) fb)
  by_cases hhalf : μ.real (M.V n) ≤ μ.real B / 2
  · -- Forward expansion doubles the left layer at each step.
    have forward (i : ℕ) (hi : i ≤ n) : (2 : ℝ)^i * M.loss μ ≤ μ.real (M.U i) := by
      induction i with
      | zero =>
        rw [pow_zero, one_mul, bal 0 (by omega), M.V_zero]
        simp
      | succ i ih =>
        have hstep := ab (M.U i) (M.U_sub i) (M.mU ha hb i)
        rw [← M.V_succ] at hstep
        have h2 := hstep.resolve_right (not_lt.mpr ((vmono hi).trans hhalf))
        rw [pow_succ', mul_assoc, bal (i+1) (by omega)]
        linarith only [h2, ih (by omega), hpos]
    exact (forward n le_rfl).trans (measureReal_mono (M.U_sub n) fa)
  · -- Above half on the right, the reverse neighbourhood of the new
    -- complement is strictly below half on the left.
    have shrink (i : ℕ) (hi : n ≤ i) (hu : i ≤ 2*n) :
        2 * μ.real (B \ M.V (i+1)) ≤ μ.real (B \ M.V i) := by
      have hstep := ba (B \ M.V (i+1)) sdiff_subset (hb.diff (M.mV ha hb _))
      have hcut := measureReal_mono (M.reverse_neighbours hs i)
        (measure_ne_top_of_subset sdiff_subset fa)
      rw [measureReal_sdiff (M.U_sub _) (M.mU ha hb _) fa, bal i hu] at hcut
      rw [measureReal_sdiff (M.V_sub i) (M.mV ha hb _) fb]
      have hlarge := (lt_of_not_ge hhalf).trans_le (vmono hi)
      rcases hstep with hstep | hstep <;> linarith only [hstep, hcut, hpos, heq, hlarge]
    have backward (j : ℕ) (hj : j ≤ n) :
        (2 : ℝ)^j * μ.real (B \ M.V (n+j)) ≤ μ.real A := by
      induction j with
      | zero =>
        rw [pow_zero, one_mul]
        exact (measureReal_mono sdiff_subset fb).trans_eq heq
      | succ j ih =>
        rw [pow_succ, mul_assoc, ← Nat.add_assoc]
        exact (mul_le_mul_of_nonneg_left (shrink (n+j) (by omega) (by omega))
          (by positivity)).trans (ih (by omega))
    have hlast : M.loss μ ≤ μ.real (B \ M.V (n+n)) := by
      rw [measureReal_sdiff (M.V_sub _) (M.mV ha hb _) fb]
      have hu := measureReal_mono (M.U_sub (n+n)) fa
      rw [bal (n+n) (by omega)] at hu
      linarith only [hu, heq]
    exact (mul_le_mul_of_nonneg_left hlast (by positivity)).trans (backward n le_rfl)

end BorelEquidecomposition.PM
