module

public import BorelEquidecomposition.SpectralGap

/-! The three-dimensional result with only Mathlib vocabulary in its
statement. Delete unused motions and enumerate the remaining pieces. -/
@[expose] public section
open MeasureTheory Set
open scoped Pointwise
namespace BorelEquidecomposition.Euclidean

theorem partition_explicit {d : ℕ} {A B : Set (Rn d)} {W : Finset (Direct d)}
    (h : Partition W A B) :
    ∃ (n : ℕ) (P : Fin n → Set (Rn d))
      (g : Fin n → (Rn d ≃ᵃⁱ[ℝ] Rn d)),
      (∀ i, (P i).Nonempty ∧ MeasurableSet (P i) ∧
        LinearEquiv.det (g i).toAffineEquiv.linear = 1 ∧ MeasurableSet (g i '' P i)) ∧
      (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧ (⋃ i, P i) = A ∧
      (∀ i j, i ≠ j → Disjoint (g i '' P i) (g j '' P j)) ∧ (⋃ i, g i '' P i) = B := by
  classical
  obtain ⟨D,m,p,a,q,b⟩ := h
  let T := {i : W // (D i).Nonempty}
  let e := (Fintype.equivFin T).symm
  let I : Fin (Fintype.card T) → W := fun j => (e j).val
  have hi : Function.Injective I := fun i j h => e.injective (Subtype.ext h)
  have hs (i : W) (h : (D i).Nonempty) : ∃ j, I j = i := by
    obtain ⟨j,hj⟩ := e.surjective ⟨i,h⟩
    exact ⟨j,congrArg Subtype.val hj⟩
  refine ⟨_,fun j => D (I j),fun j => ((I j).val).val,?_,?_,?_,?_,?_⟩
  · intro j
    exact ⟨(e j).property,m _,(I j).val.property,(m _).const_smul (I j).val⟩
  · exact fun _ _ h => p (hi.ne h)
  · rw [← a]
    refine Subset.antisymm (iUnion_mono' fun j => ⟨I j,Subset.rfl⟩) ?_
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    obtain ⟨j,rfl⟩ := hs i ⟨x,hi⟩
    exact mem_iUnion.mpr ⟨j,hi⟩
  · exact fun _ _ h => q (hi.ne h)
  · rw [← b]
    change (⋃ j, (I j).val • D (I j)) = _
    refine Subset.antisymm (iUnion_mono' fun j => ⟨I j,Subset.rfl⟩) ?_
    intro x hx
    obtain ⟨i,y,hy,rfl⟩ := mem_iUnion.mp hx
    obtain ⟨j,rfl⟩ := hs i ⟨y,hy⟩
    exact mem_iUnion.mpr ⟨j,y,hy,rfl⟩

/-- The original question, with nonempty Borel pieces on both sides. -/
theorem borel_equidecomposition_explicit
    (A B : Set (EuclideanSpace ℝ (Fin 3)))
    (ha : MeasurableSet A) (hb : MeasurableSet B)
    (ba : Bornology.IsBounded A) (bb : Bornology.IsBounded B)
    (oa : (interior A).Nonempty) (ob : (interior B).Nonempty)
    (eq : volume A = volume B) :
    ∃ (n : ℕ) (P : Fin n → Set (EuclideanSpace ℝ (Fin 3)))
      (g : Fin n → (EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3))),
      (∀ i, (P i).Nonempty ∧ MeasurableSet (P i) ∧
        LinearEquiv.det (g i).toAffineEquiv.linear = 1 ∧ MeasurableSet (g i '' P i)) ∧
      (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧ (⋃ i, P i) = A ∧
      (∀ i j, i ≠ j → Disjoint (g i '' P i) (g j '' P j)) ∧ (⋃ i, g i '' P i) = B := by
  obtain ⟨_,h⟩ := borel_equidecomposition A B ha hb ba bb oa ob eq
  exact partition_explicit h

end BorelEquidecomposition.Euclidean
