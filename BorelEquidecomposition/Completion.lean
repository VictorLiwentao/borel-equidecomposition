module

public import BorelEquidecomposition.Repair

/-!
# From completed-measure partitions to conull Borel matchings

A measurable representative equal almost everywhere to a piece may have
new overlaps. We instead choose a measurable subset of each piece before
applying its motion. Both disjointness assertions then survive pointwise.
-/

@[expose] public section

open MeasureTheory Set Function
open scoped Pointwise

namespace BorelEquidecomposition

variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
  {μ : Measure X} {W : Finset G} {A B : Set X}

/-- Finite equidecomposition with pieces measurable for the completion.
The motion on the piece indexed by w is w. Empty pieces are allowed. -/
def CompletionPartition (μ : Measure X) (W : Finset G) (A B : Set X) : Prop :=
  ∃ D : W → Set X, (∀ i, NullMeasurableSet (D i) μ) ∧
    Pairwise (Disjoint on D) ∧ (⋃ i, D i) = A ∧
    Pairwise (Disjoint on fun i : W => (i : G) • D i) ∧
    (⋃ i : W, (i : G) • D i) = B

/-- Regrouping by motion also handles descriptions that use the same
motion on multiple sets. Even countably many pieces suffice provided
the list of distinct motions is finite. -/
theorem CompletionPartition.ofIndexed {ι : Type*} [Countable ι]
    (D : ι → Set X) (w : ι → W) (hd : ∀ i, NullMeasurableSet (D i) μ)
    (pd : Pairwise (Disjoint on D)) (hA : (⋃ i, D i) = A)
    (pt : Pairwise (Disjoint on fun i => (w i : G) • D i))
    (hB : (⋃ i, (w i : G) • D i) = B) :
    CompletionPartition μ W A B := by
  let F (g : W) := ⋃ i, ⋃ (_ : w i = g), D i
  have hm (g : W) : NullMeasurableSet (F g) μ :=
    NullMeasurableSet.iUnion fun i => NullMeasurableSet.iUnion fun _ => hd i
  have same {g l : W} {i j : ι} (h : g ≠ l) (hi : w i = g) (hj : w j = l) :
      i ≠ j := by
    rintro rfl
    exact h (hi.symm.trans hj)
  refine ⟨F,hm,?_,?_,?_,?_⟩
  · intro g l h
    apply disjoint_left.mpr
    intro x hg hl
    obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp hg
    obtain ⟨j,hj,hy⟩ := mem_iUnion₂.mp hl
    exact disjoint_left.mp (pd (same h hi hj)) hx hy
  · rw [← hA]
    ext x
    constructor
    · intro hx
      obtain ⟨g,hg⟩ := mem_iUnion.mp hx
      obtain ⟨i,_,hi⟩ := mem_iUnion₂.mp hg
      exact mem_iUnion.mpr ⟨i,hi⟩
    · intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨w i,mem_iUnion₂.mpr ⟨i,rfl,hi⟩⟩
  · intro g l h
    apply disjoint_left.mpr
    rintro z ⟨x,hx,ex⟩ ⟨y,hy,ey⟩
    obtain ⟨i,hi,hx'⟩ := mem_iUnion₂.mp hx
    obtain ⟨j,hj,hy'⟩ := mem_iUnion₂.mp hy
    exact disjoint_left.mp (pt (same h hi hj))
      (show z ∈ (w i:G) • D i from ⟨x,hx',by rw [hi]; exact ex⟩)
      ⟨y,hy',by rw [hj]; exact ey⟩
  · rw [← hB]
    ext z
    constructor
    · intro hz
      obtain ⟨g,x,hx,he⟩ := mem_iUnion.mp hz
      obtain ⟨i,hi,hx'⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion.mpr ⟨i,x,hx',by rw [hi]; exact he⟩
    · intro hz
      obtain ⟨i,x,hx,he⟩ := mem_iUnion.mp hz
      exact mem_iUnion.mpr ⟨w i,x,mem_iUnion₂.mpr ⟨i,rfl,hx⟩,he⟩

variable [MeasurableConstSMul G X]

private theorem glueMotions (E : W → Set X) (hE : ∀ i, MeasurableSet (E i))
    (hdis : Pairwise (Disjoint on E)) :
    ∃ f : X → X, Measurable f ∧ ∀ i : W, ∀ x ∈ E i, f x = (i:G) • x := by
  classical
  let f (x : X) := if h : ∃ i, x ∈ E i then (h.choose : G) • x else x
  have onPiece (i : W) (x : X) (hx : x ∈ E i) : f x = (i:G) • x := by
    have ex : ∃ i, x ∈ E i := ⟨i,hx⟩
    have he : ex.choose = i := by
      by_contra h
      exact disjoint_left.mp (hdis h) ex.choose_spec hx
    unfold f
    rw [dite_eq_left ex,he]
  refine ⟨f,?_,onPiece⟩
  intro s hs
  have eq : f ⁻¹' s = (s \ ⋃ i, E i) ∪
      ⋃ i : W, (E i ∩ (fun x => (i:G) • x) ⁻¹' s) := by
    ext x
    constructor
    · intro hx
      by_cases h : ∃ i, x ∈ E i
      · obtain ⟨i,hi⟩ := h
        refine Or.inr (mem_iUnion.mpr ⟨i,hi,?_⟩)
        change (i:G) • x ∈ s
        rwa [← onPiece i x hi]
      · have he : f x = x := by unfold f; rw [dite_eq_right h]
        exact Or.inl ⟨he ▸ (show f x ∈ s from hx),fun h' => h (mem_iUnion.mp h')⟩
    · rintro (⟨hx,hn⟩ | h)
      · have he : ¬ ∃ i, x ∈ E i := fun h => hn (mem_iUnion.mpr h)
        change f x ∈ s
        unfold f
        rwa [dite_eq_right he]
      · obtain ⟨i,hi,hx⟩ := mem_iUnion.mp h
        change f x ∈ s
        rw [onPiece i x hi]
        exact hx
  rw [eq]
  exact (hs.diff (MeasurableSet.iUnion hE)).union
    (MeasurableSet.iUnion fun i => (hE i).inter (hs.preimage (measurable_const_smul _)))

/-- Shrinking the pieces of a completed-measure equidecomposition gives
a Borel bijection on conull subsets, with no change to the finite list. -/
theorem CompletionPartition.conull [SMulInvariantMeasure G X μ]
    (h : CompletionPartition μ W A B) : ConullMatch μ W A B := by
  obtain ⟨D,hd,pd,rfl,pt,rfl⟩ := h
  choose E sub he eq using fun i => (hd i).exists_measurable_subset_ae_eq
  have hn (i : W) : μ (D i \ E i) = 0 := (ae_eq_set.mp (eq i)).2
  have pe : Pairwise (Disjoint on E) :=
    fun i j hij => Disjoint.mono (sub i) (sub j) (pd hij)
  obtain ⟨f,hf,act⟩ := glueMotions E he pe
  refine ⟨⋃ i, E i, ⋃ i : W, (i:G) • E i,
    iUnion_mono sub, iUnion_mono (fun i => image_mono (sub i)),
    MeasurableSet.iUnion he, MeasurableSet.iUnion (fun i => (he i).const_smul _), ?_, ?_,
    f,⟨hf,?_⟩,?_,?_,?_⟩
  · refine measure_mono_null ?_ (measure_iUnion_null hn)
    rintro x ⟨hx,hx'⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i,hi,fun h => hx' (mem_iUnion.mpr ⟨i,h⟩)⟩
  · have hnull (i : W) : μ ((i:G) • (D i \ E i)) = 0 := by rw [measure_smul,hn]
    refine measure_mono_null ?_ (measure_iUnion_null hnull)
    rintro y ⟨hy,hy'⟩
    obtain ⟨i,x,hx,rfl⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨i,x,⟨hx,fun h => hy' (mem_iUnion.mpr ⟨i,x,h,rfl⟩)⟩,rfl⟩
  · intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact ⟨i,i.2,act i x hi⟩
  · intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i,x,hi,(act i x hi).symm⟩
  · intro x hx y hy hxy
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hy
    rw [act i x hi,act j y hj] at hxy
    by_cases hij : i = j
    · subst j
      exact MulAction.injective (i:G) hxy
    · exact (disjoint_left.mp (pt hij)
        (show (i:G) • x ∈ (i:G) • D i from ⟨x,sub i hi,rfl⟩) ⟨y,sub j hj,hxy.symm⟩).elim
  · intro y hy
    obtain ⟨i,x,hx,rfl⟩ := mem_iUnion.mp hy
    exact ⟨x,mem_iUnion.mpr ⟨i,hx⟩,act i x hx⟩

end BorelEquidecomposition
