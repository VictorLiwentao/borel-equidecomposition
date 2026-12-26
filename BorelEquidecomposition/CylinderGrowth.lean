module

public import BorelEquidecomposition.Expansion

/-! A cylinder and its rotated preimage are independent in a cube.
If a set is close to that cylinder and moves very little, it must
therefore be close in measure to the empty set or to the whole cube. -/
@[expose] public section
open MeasureTheory Set
open scoped ENNReal symmDiff
namespace BorelEquidecomposition

private theorem cost_bound {x y M u δ : ℝ} (hx : 0 ≤ x) (hx' : x ≤ M)
    (hy : 0 ≤ y) (hy' : y ≤ M) (hp : 0 < M)
    (h₁ : x ≤ y + u) (h₂ : y ≤ x + u) (h₃ : u ≤ 4 * δ)
    (h₄ : y * (M-y) ≤ (u + (δ + u)) * M) :
    x + (13 * M)⁻¹ * x * (M-x) ≤ x + δ := by
  have h : |(x-y)*(M-x-y)| ≤ u * M := by
    rw [abs_mul]
    exact mul_le_mul (abs_le.mpr ⟨by linarith,by linarith⟩)
      (abs_le.mpr ⟨by linarith,by linarith⟩) (abs_nonneg _) (by linarith)
  apply add_le_add_right
  rw [mul_assoc, inv_mul_le_iff₀ (by positivity)]
  linarith [le_trans (le_abs_self _) h, mul_le_mul_of_nonneg_right h₃ hp.le]

theorem growth_of_cylinder {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
    {μ : Measure X} [SMulInvariantMeasure G X μ]
    {P E C N : Set X} {g : G} (hp : μ P ≠ ∞) (hP : 0 < μ.real P)
    (he : MeasurableSet E) (ec : E ⊆ N) (hn : N ⊆ P) (hc : C ⊆ P)
    (move : ∀ x ∈ E, g • x ∈ N)
    (indep : μ.real (C \ (g • ·) ⁻¹' C) * μ.real P = μ.real C * (μ.real P - μ.real C))
    (close : μ.real (E ∆ C) ≤ 4 * (μ.real N - μ.real E)) :
    μ.real E + (13 * μ.real P)⁻¹ * μ.real E * (μ.real P - μ.real E) ≤ μ.real N := by
  have ep := ec.trans hn
  have hf := measure_ne_top_of_subset hn hp
  have ha : E ∆ C ⊆ P := union_subset (sdiff_subset.trans ep) (sdiff_subset.trans hc)
  have hd := measure_ne_top_of_subset ha hp
  have h₁ : μ.real E ≤ μ.real C + μ.real (E ∆ C) := by
    refine (measureReal_mono ?_ (measure_ne_top_of_subset (union_subset hc ha) hp)).trans
      (measureReal_union_le _ _)
    exact fun x hx => or_iff_not_imp_left.mpr fun h => Or.inl ⟨hx,h⟩
  have h₂ : μ.real C ≤ μ.real E + μ.real (E ∆ C) := by
    refine (measureReal_mono ?_ (measure_ne_top_of_subset (union_subset ep ha) hp)).trans
      (measureReal_union_le _ _)
    exact fun x hx => or_iff_not_imp_left.mpr fun h => Or.inr ⟨hx,h⟩
  have sub : C \ (g • ·) ⁻¹' C ⊆ (E ∆ C) ∪ (g • ·) ⁻¹' ((N \ E) ∪ (E ∆ C)) := by
    rintro x ⟨hx,hnx⟩
    by_cases h : x ∈ E
    · right
      by_cases k : g • x ∈ E
      · exact Or.inr (Or.inl ⟨k,hnx⟩)
      · exact Or.inl ⟨move x h,k⟩
    · exact Or.inl (Or.inr ⟨hx,h⟩)
  have hv : μ ((g • ·) ⁻¹' ((N \ E) ∪ (E ∆ C))) ≠ ∞ := by
    rw [measure_preimage_smul]
    exact measure_ne_top_of_subset (union_subset (sdiff_subset.trans hn) ha) hp
  have ht := (measureReal_mono sub (measure_union_ne_top hd hv)).trans (measureReal_union_le _ _)
  rw [show μ.real ((g • ·) ⁻¹' ((N \ E) ∪ (E ∆ C))) = μ.real ((N \ E) ∪ (E ∆ C)) by
    rw [measureReal_def,measure_preimage_smul]; rfl] at ht
  have hdt := ht.trans (add_le_add le_rfl (measureReal_union_le _ _))
  rw [measureReal_sdiff ec he hf] at hdt
  have hfin := cost_bound measureReal_nonneg (measureReal_mono ep hp)
    measureReal_nonneg (measureReal_mono hc hp) hP h₁ h₂ close
    (indep.symm.le.trans (mul_le_mul_of_nonneg_right hdt hP.le))
  rwa [add_sub_cancel] at hfin

end BorelEquidecomposition
