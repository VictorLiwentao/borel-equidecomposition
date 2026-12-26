module

public import Mathlib.MeasureTheory.Group.Action
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic

/-! Piecewise motions retain the finite set of allowed moves. -/
@[expose] public section

open Set Function MeasureTheory
open scoped Pointwise
namespace BorelEquidecomposition

variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
variable {W V : Finset G} {A B C D : Set X} {f g : X → X}

/-- The extension of the map off the source is immaterial. -/
structure Moves (W : Finset G) (A : Set X) (f : X → X) : Prop where
  measurable : Measurable f
  motion : ∀ x ∈ A, ∃ w ∈ W, f x = w • x

def Injects (W : Finset G) (A B : Set X) : Prop :=
  ∃ f : X → X, Moves W A f ∧ MapsTo f A B ∧ InjOn f A

def Equidec (W : Finset G) (A B : Set X) : Prop :=
  ∃ f : X → X, Moves W A f ∧ BijOn f A B

theorem Moves.restrict (hf : Moves W A f) (h : C ⊆ A) : Moves W C f :=
  ⟨hf.measurable, fun x hx => hf.motion x (h hx)⟩

theorem Moves.enlarge (hf : Moves W A f) (h : W ⊆ V) : Moves V A f := by
  refine ⟨hf.measurable, fun x hx => ?_⟩
  obtain ⟨w, hw, he⟩ := hf.motion x hx
  exact ⟨w, h hw, he⟩

theorem Injects.comp [DecidableEq G] (hg : Injects V B C) (hf : Injects W A B) :
    Injects (V * W) A C := by
  obtain ⟨f, hf, hfm, hfi⟩ := hf
  obtain ⟨g, hg, hgm, hgi⟩ := hg
  refine ⟨g ∘ f, ⟨hg.measurable.comp hf.measurable, ?_⟩, hgm.comp hfm, hgi.comp hfi hfm⟩
  intro x hx
  obtain ⟨w, hw, ew⟩ := hf.motion x hx
  obtain ⟨v, hv, ev⟩ := hg.motion (f x) (hfm hx)
  exact ⟨v*w, Finset.mem_mul.mpr ⟨v,hv,w,hw,rfl⟩, by rw [comp_apply, ev, ew, mul_smul]⟩

variable [MeasurableConstSMul G X]

theorem measurable_translate (w : G) (hA : MeasurableSet A) : MeasurableSet (w • A) := by
  rw [← preimage_smul_inv]
  exact (measurable_const_smul w⁻¹) hA

/-- First successful branch of a finite Borel test, with the identity as fallback. -/
theorem select (W : Finset G) (p : X → X → Prop)
    (hp : ∀ w ∈ W, MeasurableSet {x | p x (w • x)}) :
    ∃ f : X → X, Measurable f ∧ ∀ x, (∃ w ∈ W, p x (w • x)) →
        (∃ w ∈ W, f x = w • x) ∧ p x (f x) := by
  classical
  induction W using Finset.induction_on with
  | empty => exact ⟨id, measurable_id, fun x hx => by simp at hx⟩
  | @insert a s ha ih =>
    obtain ⟨f,hf,h⟩ := ih fun w hw => hp w (Finset.mem_insert_of_mem hw)
    let U := {x | p x (a • x)}
    refine ⟨U.piecewise (a • ·) f,
      Measurable.piecewise (hp a (Finset.mem_insert_self _ _)) (measurable_const_smul a) hf,
      fun x hx => ?_⟩
    by_cases hxU : x ∈ U
    · rw [Set.piecewise_eq_of_mem _ _ _ hxU]
      exact ⟨⟨a,Finset.mem_insert_self _ _,rfl⟩,hxU⟩
    · rw [Set.piecewise_eq_of_notMem _ _ _ hxU]
      obtain ⟨w,hw,hwx⟩ := hx
      rcases Finset.mem_insert.mp hw with rfl|hw
      · exact (hxU hwx).elim
      obtain ⟨⟨v,hv,hv'⟩,h'⟩ := h x ⟨w,hw,hwx⟩
      exact ⟨⟨v,Finset.mem_insert_of_mem hv,hv'⟩,h'⟩

variable [MeasurableEq X]

theorem Moves.image (hf : Moves W A f) (hA : MeasurableSet A) : MeasurableSet (f '' A) := by
  have eq : f '' A = ⋃ w ∈ (W : Set G), w • (A ∩ {x | f x = w • x}) := by
    ext y
    simp only [mem_iUnion, mem_image, mem_smul_set, mem_inter_iff, mem_ofPred_eq, Finset.mem_coe]
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨w,hw,he⟩ := hf.motion x hx
      exact ⟨w,hw,x,⟨hx,he⟩,he.symm⟩
    · rintro ⟨w,_,x,⟨hx,he⟩,rfl⟩
      exact ⟨x,hx,he⟩
  rw [eq]
  exact MeasurableSet.biUnion W.countable_toSet fun w _ => measurable_translate w
    (hA.inter (measurableSet_eq_fun hf.measurable (measurable_const_smul w)))

theorem Equidec.symm [DecidableEq G] (h : Equidec W A B) (hA : MeasurableSet A) :
    Equidec W⁻¹ B A := by
  obtain ⟨f,hf,hb⟩ := h
  obtain ⟨g,hg,hsel⟩ := select W⁻¹ (fun y x => x ∈ A ∧ f x = y)
    (fun w _ => (hA.preimage (measurable_const_smul w)).inter
      (measurableSet_eq_fun (hf.measurable.comp (measurable_const_smul w)) measurable_id))
  have gin : ∀ y ∈ B, (∃ w ∈ W⁻¹, g y = w • y) ∧ g y ∈ A ∧ f (g y) = y := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := hb.surjOn hy
    obtain ⟨w,hw,he⟩ := hf.motion x hx
    apply hsel
    refine ⟨w⁻¹, Finset.mem_inv.mpr ⟨w,hw,rfl⟩, ?_⟩
    rw [he, inv_smul_smul]
    exact ⟨hx,he⟩
  refine ⟨g, ⟨hg,fun y hy => (gin y hy).1⟩, hb.symm ⟨?_,?_⟩⟩
  · intro y hy
    exact (gin y hy).2.2
  · intro x hx
    exact hb.injOn (gin _ (hb.mapsTo hx)).2.1 hx (gin _ (hb.mapsTo hx)).2.2

omit [MeasurableEq X] [MeasurableConstSMul G X] in
theorem Equidec.combine [DecidableEq G] (h : Equidec W A B) (k : Equidec V C D)
    (hA : MeasurableSet A) (ha : Disjoint A C) (hb : Disjoint B D) :
    Equidec (W ∪ V) (A ∪ C) (B ∪ D) := by
  classical
  obtain ⟨f,hf,bf⟩ := h
  obtain ⟨g,hg,bg⟩ := k
  let u := A.piecewise f g
  have uA : EqOn f u A := fun x hx => (piecewise_eq_of_mem _ _ _ hx).symm
  have uC : EqOn g u C := fun x hx =>
    (piecewise_eq_of_notMem _ _ _ (fun hax => disjoint_left.mp ha hax hx)).symm
  have a := bf.congr uA
  have c := bg.congr uC
  refine ⟨u, ⟨Measurable.piecewise hA hf.measurable hg.measurable, ?_⟩, a.union c ?_⟩
  · rintro x (hx|hx)
    · rw [← uA hx]
      exact (hf.enlarge Finset.subset_union_left).motion x hx
    · rw [← uC hx]
      exact (hg.enlarge Finset.subset_union_right).motion x hx
  · rintro x (hx|hx) y (hy|hy) e
    · exact a.injOn hx hy e
    · exact (disjoint_left.mp hb (a.mapsTo hx) (e.symm ▸ c.mapsTo hy)).elim
    · exact (disjoint_left.mp hb (e.symm ▸ a.mapsTo hy) (c.mapsTo hx)).elim
    · exact c.injOn hx hy e

end BorelEquidecomposition
