module

public import BorelEquidecomposition.Repair

/-! Passage from a bijection supported on finitely many motions to actual
partitions, and necessity of equality of volume. -/
@[expose] public section

namespace BorelEquidecomposition
open MeasureTheory Function Set
open scoped Pointwise
variable {G X : Type*} [Group G] [MulAction G X]
  [MeasurableSpace X] [MeasurableConstSMul G X] [MeasurableEq X]
  {W : Finset G} {A B : Set X}

/-- The two partitions in the definition on page 1. Empty pieces are permitted. -/
def Partition (W : Finset G) (A B : Set X) : Prop :=
  ∃ D : W → Set X, (∀ i, MeasurableSet (D i)) ∧
    Pairwise (Disjoint on D) ∧ (⋃ i, D i) = A ∧
    Pairwise (Disjoint on fun i : W => (i : G) • D i) ∧
    (⋃ i : W, (i : G) • D i) = B

theorem Equidec.partition (h : Equidec W A B) (ha : MeasurableSet A) :
    Partition W A B := by
  classical
  obtain ⟨f,hf,bf⟩ := h
  let e := Fintype.equivFin W
  let C := fun i => A ∩ {x | f x = (e.symm i : G) • x}
  have hC : ∀ i, MeasurableSet (C i) := fun i => ha.inter
    (measurableSet_eq_fun hf.measurable (measurable_const_smul _))
  let D := fun i : W => disjointed C (e i)
  have hd : ∀ i : W, D i ⊆ A ∩ {x | f x = (i : G) • x} := by
    intro i
    simpa [C,D] using (disjointed_le C (e i))
  have md : ∀ i, MeasurableSet (D i) := by
    intro i
    unfold D
    rw [disjointed_apply,Finset.sup_eq_iSup]
    exact (hC _).diff (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => hC j)
  have pd : Pairwise (Disjoint on D) :=
    fun _ _ h => disjoint_disjointed C (e.injective.ne h)
  have ud : (⋃ i, D i) = A := by
    have u : (⋃ i, D i) = ⋃ j, disjointed C j :=
      e.surjective.iUnion_comp (disjointed C)
    rw [u,iUnion_disjointed]
    exact subset_antisymm (iUnion_subset fun i => inter_subset_left) fun x hx => by
      obtain ⟨w,hw,eq⟩ := hf.motion x hx
      exact mem_iUnion.mpr ⟨e ⟨w,hw⟩,hx,by simpa using eq⟩
  have im : (fun i : W => (i : G) • D i) = (fun i => f '' D i) := by
    funext i
    exact image_congr (fun x hx => (hd i hx).2.symm)
  refine ⟨D,md,pd,ud,?_,?_⟩
  · rw [im]
    intro i j h
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
    have he := bf.injOn (hd j hy).1 (hd i hx).1 eq
    subst y
    exact disjoint_left.mp (pd h) hx hy
  · change (⋃ i, (fun i : W => (i : G) • D i) i) = B
    rw [im,← image_iUnion,ud,bf.image_eq]

omit [MeasurableEq X] in
theorem Partition.volume (μ : Measure X) [SMulInvariantMeasure G X μ]
    (h : Partition W A B) : μ A = μ B := by
  obtain ⟨D,md,pd,rfl,pe,rfl⟩ := h
  rw [measure_iUnion pd md, measure_iUnion pe (fun i => (md i).const_smul _)]
  simp

end BorelEquidecomposition
