module

public import BorelEquidecomposition.SpinBase
public import Mathlib.Analysis.PSeries
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Choosing four extra rotations

Use a single sample of four independent unit quaternions for all layers.
The summable probabilities concern the event that all four choices fail
on a given layer. Borel–Cantelli needs no independence between layers.
-/

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal Classical

namespace BorelEquidecomposition.Angular.Harmonic

/-- A summable fourth power yields one fixed set of at most four points
which is never contained in the bad set beyond some index. -/
theorem four_avoid_card {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (U : ℕ → Set X)
    (hs : Summable fun n => μ.real (U n) ^ 4) :
    ∃ (W : Finset X) (N : ℕ), W.card ≤ 4 ∧ ∀ n ≥ N, ∃ g ∈ W, g ∉ U n := by
  let m := (μ.prod μ).prod (μ.prod μ)
  let T := fun n => (U n ×ˢ U n) ×ˢ (U n ×ˢ U n)
  have e (n : ℕ) : ENNReal.ofReal (μ.real (U n) ^ 4) = m (T n) := by
    rw [← ofReal_measureReal (measure_ne_top m (T n))]
    unfold m T
    rw [measureReal_prod_prod, measureReal_prod_prod]
    congr 1
    ring
  have he : (∑' n, m (T n)) ≠ ∞ := by
    simp_rw [← e]
    exact hs.tsum_ofReal_ne_top
  obtain ⟨⟨⟨a,b⟩,⟨c,d⟩⟩, hh⟩ := (ae_eventually_notMem he).exists
  obtain ⟨N, hn⟩ := eventually_atTop.mp hh
  let W : Finset X := {a,b,c,d}
  refine ⟨W, N, ?_, ?_⟩
  · have h₁ := Finset.card_insert_le a ({b,c,d} : Finset X)
    have h₂ := Finset.card_insert_le b ({c,d} : Finset X)
    have h₃ := Finset.card_insert_le c ({d} : Finset X)
    unfold W
    rw [Finset.card_singleton] at h₃
    omega
  intro n hN
  by_contra! h
  exact hn n hN ⟨⟨h a (by simp [W]), h b (by simp [W])⟩,
    ⟨h c (by simp [W]), h d (by simp [W])⟩⟩

theorem four_avoid (U : ℕ → Set K) (C : ℝ)
    (hb : ∀ n, (spinProb : Measure K).real (U n) ^ 4 ≤ C / ((n:ℝ)+1)^2) :
    ∃ (W : Finset K) (N : ℕ), ∀ n ≥ N, ∃ g ∈ W, g ∉ U n := by
  have hs : Summable fun n : ℕ => C / ((n:ℝ)+1)^2 := by
    have h := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left C
    have hh := (summable_nat_add_iff 1).mpr h
    simpa only [Nat.cast_add, Nat.cast_one, mul_one_div] using hh
  obtain ⟨W, N, _, h⟩ := four_avoid_card (spinProb : Measure K) U
    (Summable.of_nonneg_of_le (fun _ => by positivity) hb hs)
  exact ⟨W, N, h⟩

end BorelEquidecomposition.Angular.Harmonic
