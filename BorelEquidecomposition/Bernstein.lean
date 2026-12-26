module

public import BorelEquidecomposition.Pieces

/-! Measurable Schröder–Bernstein with a finite displacement bound. -/
@[expose] public section

open Set Function MeasureTheory
open scoped Pointwise
namespace BorelEquidecomposition
variable {G X : Type*} [Group G] [DecidableEq G] [MulAction G X]
  [MeasurableSpace X] [MeasurableConstSMul G X] [MeasurableEq X]
  {W V : Finset G} {A B : Set X}

/-- The infinite part of the construction selects a Borel subset.
The map itself uses only one forward step or one reverse step. -/
theorem schroederBernstein (ha : MeasurableSet A) (hb : MeasurableSet B)
    (i : Injects W A B) (j : Injects V B A) : Equidec (W ∪ V⁻¹) A B := by
  obtain ⟨f,hf,fm,fi⟩ := i
  obtain ⟨g,hg,gm,gi⟩ := j
  let Z : ℕ → Set X := Nat.rec (A \ g '' B) fun _ s => g '' (f '' s)
  have hz : ∀ n, Z n ⊆ A ∧ MeasurableSet (Z n) := by
    intro n
    induction n with
    | zero => exact ⟨sdiff_subset, ha.diff (hg.image hb)⟩
    | succ n ih =>
      have hf' : f '' Z n ⊆ B := (fm.mono_left ih.1).image_subset
      exact ⟨(gm.mono_left hf').image_subset, (hg.restrict hf').image
        ((hf.restrict ih.1).image ih.2)⟩
  let U := ⋃ n, Z n
  have hu : U ⊆ A := iUnion_subset fun i => (hz i).1
  have hm : MeasurableSet U := MeasurableSet.iUnion fun i => (hz i).2
  have hv : f '' U ⊆ B := (fm.mono_left hu).image_subset
  have hm' := (hf.restrict hu).image hm
  have step : g '' (f '' U) ⊆ U := by
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨n+1, show g (f x) ∈ g '' (f '' Z n) from
      ⟨f x,⟨x,hn,rfl⟩,rfl⟩⟩
  have eq : g '' (B \ f '' U) = A \ U := by
    ext x
    constructor
    · rintro ⟨y,⟨hy,hn⟩,rfl⟩
      refine ⟨gm hy, ?_⟩
      intro h
      obtain ⟨n,hn'⟩ := mem_iUnion.mp h
      cases n with
      | zero => exact hn'.2 ⟨y,hy,rfl⟩
      | succ n =>
        change g y ∈ g '' (f '' Z n) at hn'
        obtain ⟨z,hz',he⟩ := hn'
        have hzu : z ∈ f '' U := image_mono (subset_iUnion Z n) hz'
        exact hn (gi (hv hzu) hy he ▸ hzu)
    · rintro ⟨hx,hn⟩
      have hx' : x ∈ g '' B := by
        by_contra hn'
        exact hn (mem_iUnion.mpr ⟨0,hx,hn'⟩)
      obtain ⟨y,hy,rfl⟩ := hx'
      exact ⟨y,⟨hy,fun h => hn (step ⟨y,h,rfl⟩)⟩,rfl⟩
  have left : Equidec W U (f '' U) :=
    ⟨f,hf.restrict hu,(fi.mono hu).bijOn_image⟩
  have right : Equidec V (B \ f '' U) (A \ U) := by
    rw [← eq]
    exact ⟨g,hg.restrict sdiff_subset,(gi.mono sdiff_subset).bijOn_image⟩
  have c := left.combine (right.symm (hb.diff hm')) hm
    (disjoint_left.mpr fun _ h k => k.2 h) (disjoint_left.mpr fun _ h k => k.2 h)
  rwa [union_sdiff_cancel hu, union_sdiff_cancel hv] at c
end BorelEquidecomposition
