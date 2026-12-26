module

public import BorelEquidecomposition.MatchGrowth
public import BorelEquidecomposition.Variational

/-!
# Selecting an affordable augmenting layer

A positive loss forces an unmatched right vertex on a set of positive
measure in some finite alternating layer. Minimality gives a bound on
the cost of editing that layer, independently of the eventual gain.
-/

@[expose] public section

open Set MeasureTheory
open scoped ENNReal

namespace BorelEquidecomposition.PM

variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
  [MeasurableConstSMul G X] [MeasurableEq X] {W : Finset G} {A B : Set X}
  {μ : Measure X} [SMulInvariantMeasure G X μ]

theorem step (M : PM W A B) (hs : ∀ g ∈ W, g⁻¹ ∈ W)
    (ha : MeasurableSet A) (hb : MeasurableSet B) (fa : μ A ≠ ∞) (eq : μ A = μ B)
    (ab : NeighbourExpansion μ W A B) (ba : NeighbourExpansion μ W B A)
    (hl : 0 < M.loss μ) :
    ∃ n : ℕ, μ ((M.V (n+1) \ M.V n) \ M.R) ≠ 0 ∧
      ∀ u : ℝ, 0 ≤ u → u ≤ M.loss μ →
        (n+1 : ℝ) * (M.loss μ - u) ≤
          100 * Real.sqrt (μ.real A) * Real.sqrt (M.loss μ) -
          100 * Real.sqrt (μ.real A) * Real.sqrt u := by
  classical
  -- Otherwise arbitrarily many rounds of doubling would fit in A.
  have exists_layer : ∃ n : ℕ, μ (M.V (n+1) \ M.R) ≠ 0 := by
    by_contra! h
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (μ.real A / M.loss μ)
      (show (1 : ℝ) < 2 by norm_num)
    apply ((div_lt_iff₀ hl).mp hk).not_ge
    apply M.growth hs ha hb fa eq ab ba k
    rintro (_ | i) _
    · simp [M.V_zero]
    · exact h i

  let n := Nat.find exists_layer
  have early (i : ℕ) (hi : i ≤ n) : μ (M.V i \ M.R) = 0 := by
    cases i with
    | zero => simp [M.V_zero]
    | succ i =>
      exact not_ne_iff.mp (Nat.find_min exists_layer (show i < n from hi))

  refine ⟨n, ?_, ?_⟩
  · -- Removing the preceding null layer leaves a positive unmatched shell.
    intro hzero
    apply Nat.find_spec exists_layer
    have hsub : M.V (n+1) \ M.R ⊆
        (M.V n \ M.R) ∪ ((M.V (n+1) \ M.V n) \ M.R) := by
      rintro x ⟨hx, hxr⟩
      by_cases hxn : x ∈ M.V n
      · exact Or.inl ⟨hxn, hxr⟩
      · exact Or.inr ⟨⟨hx, hxn⟩, hxr⟩
    exact measure_mono_null hsub (measure_union_null (early n le_rfl) hzero)
  · -- Apply the cost bound at k+1, where 2k ≤ n < 2(k+1).
    intro u hu hle
    have hg := M.growth hs ha hb fa eq ab ba (n/2)
      (fun i hi => early i (by omega))
    have hc : (n : ℝ) + 1 ≤ 2 * (((n/2 + 1 : ℕ) : ℝ)) := by
      exact_mod_cast (show n + 1 ≤ 2 * (n/2 + 1) from by omega)
    apply (mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hle)).trans
    exact sqrt_edit (n := n/2 + 1) (by omega) hg hu hle

end BorelEquidecomposition.PM
