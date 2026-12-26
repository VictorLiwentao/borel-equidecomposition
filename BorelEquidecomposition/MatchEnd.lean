module

public import BorelEquidecomposition.Variational
public import BorelEquidecomposition.MatchLimit

/-!
# Conull matching by minimizing the unmatched measure

The order on partial matchings charges each edit to the decrease in its
square-root potential. A minimum in this order has zero loss whenever
a positive loss always admits one more strict improvement.
-/

@[expose] public section

namespace BorelEquidecomposition.PM

open Set Function MeasureTheory
open scoped ENNReal

variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
  {W : Finset G} {A B : Set X} {μ : Measure X}

/-- Potential paying for all later changes to a partial matching. -/
noncomputable def price (μ : Measure X) (M : PM W A B) : ℝ :=
  100 * Real.sqrt (μ.real A) * Real.sqrt (M.loss μ)

theorem price_nonneg (μ : Measure X) (M : PM W A B) : 0 ≤ M.price μ := by
  unfold price
  positivity

theorem price_mono {M N : PM W A B} (h : M.loss μ ≤ N.loss μ) :
    M.price μ ≤ N.price μ :=
  mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (by positivity)

theorem Edit.refl (μ : Measure X) (M : PM W A B) : Edit μ M M 0 :=
  ⟨by simp,∅,MeasurableSet.empty,empty_subset _,measureReal_empty.le,fun _ _ => rfl⟩

theorem Edit.mono {M N : PM W A B} {c d : ℝ} (h : Edit μ M N c) (hcd : c ≤ d) :
    Edit μ M N d := by
  obtain ⟨sub,Z,mz,za,hz,eq⟩ := h
  exact ⟨sub,Z,mz,za,hz.trans hcd,eq⟩

theorem Edit.trans {M N L : PM W A B} {c d : ℝ}
    (h : Edit μ M N c) (h' : Edit μ N L d) : Edit μ M L (c+d) := by
  obtain ⟨n,Z,mz,za,hz,eq⟩ := h
  obtain ⟨n',Z',mz',za',hz',eq'⟩ := h'
  refine ⟨measure_mono_null ?_ (measure_union_null n n'),Z ∪ Z',mz.union mz',
    union_subset za za',(measureReal_union_le _ _).trans (add_le_add hz hz'),?_⟩
  · rintro x ⟨hx,hx'⟩
    by_cases hy : x ∈ N.D
    · exact Or.inr ⟨hy,hx'⟩
    · exact Or.inl ⟨hx,hy⟩
  · intro x hx
    exact (eq ⟨hx.1,fun h => hx.2 (Or.inl h)⟩).trans
      (eq' ⟨hx.1,fun h => hx.2 (Or.inr h)⟩)

/-- A successor-minimal partial matching exists even if the measure of
the unmatched part has no positive lower bound. The limit matching has
price at most every earlier price, by monotonicity in its loss. -/
theorem price_minimum (ha : MeasurableSet A) (fa : μ A ≠ ∞) (W : Finset G) (B : Set X) :
    ∃ M : PM W A B, ∀ N : PM W A B, Edit μ M N (M.price μ - N.price μ) →
      M.loss μ ≤ N.loss μ := by
  let : Nonempty (PM W A B) :=
    ⟨⟨∅,id,MeasurableSet.empty,empty_subset _,⟨measurable_id,by simp⟩,mapsTo_empty _ _,
      injOn_empty _⟩⟩
  let r := fun M N : PM W A B => Edit μ M N (M.price μ - N.price μ)
  refine minimum r (loss μ) (fun _ => measureReal_nonneg) ?_ ?_ ?_
  · intro M
    unfold r
    rw [sub_self]
    exact Edit.refl μ M
  · intro M N L h h'
    unfold r at *
    exact (h.trans h').mono (by linarith)
  · intro M h
    obtain ⟨N,hedit,hloss⟩ := editLimit ha fa M (fun i => (M i).price μ)
      (fun i => price_nonneg μ (M i)) h
    have hbd : BddBelow (range fun i => (M i).loss μ) :=
      ⟨0,by rintro _ ⟨i,rfl⟩; exact measureReal_nonneg⟩
    have hle : N.price μ ≤ ⨅ i, (M i).price μ :=
      le_ciInf fun i => price_mono (hloss.trans_le (ciInf_le hbd i))
    exact ⟨N,fun i => (hedit i).mono (sub_le_sub_left hle _),hloss⟩

variable [MeasurableConstSMul G X] [MeasurableEq X] [SMulInvariantMeasure G X μ]

/-- The minimum has zero loss under the strict improvement condition.
Transfer of mass by the partial matching makes its range conull too. -/
theorem finish (ha : MeasurableSet A) (hb : MeasurableSet B)
    (fa : μ A ≠ ∞) (eq : μ A = μ B)
    (progress : ∀ M : PM W A B, 0 < M.loss μ →
      ∃ N : PM W A B, N.loss μ < M.loss μ ∧ Edit μ M N (M.price μ - N.price μ)) :
    ConullMatch μ W A B := by
  obtain ⟨M,hM⟩ := price_minimum ha fa W B
  have hzero : M.loss μ = 0 := by
    refine le_antisymm (le_of_not_gt ?_) measureReal_nonneg
    intro hpos
    obtain ⟨N,hs,he⟩ := progress M hpos
    exact hs.not_ge (hM N he)
  have hD : μ (A \ M.D) = 0 :=
    (measureReal_eq_zero_iff (measure_ne_top_of_subset sdiff_subset fa)).mp hzero
  have hR : μ M.R = μ B :=
    (M.mass μ (Subset.refl M.D) M.md).trans
      ((measure_eq_measure_of_null_sdiff M.da hD).trans eq)
  have hfin : μ M.R ≠ ∞ := by rw [hR,← eq]; exact fa
  have hm : MeasurableSet M.R := by
    simpa only [inter_eq_right.mpr M.R_sub] using hb.inter M.mR
  refine ⟨M.D,M.R,M.da,M.R_sub,M.md,hm,hD,?_,M.f,M.mf,M.inj.bijOn_image⟩
  rw [measure_sdiff M.R_sub hm.nullMeasurableSet hfin,hR,tsub_self]

end BorelEquidecomposition.PM
