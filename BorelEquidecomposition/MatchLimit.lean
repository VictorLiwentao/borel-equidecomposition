module

public import BorelEquidecomposition.Partial

/-!
# Limits of summably edited partial matchings

A telescoping potential controls the union of all edits from any chosen
stage onwards. Points hit by infinitely many edits, and points dropped
from a domain even once, belong to a measurable null set. Away from this
set the domains are increasing and the matching stabilizes pointwise.
-/

@[expose] public section

open Set Function MeasureTheory
open scoped ENNReal

namespace BorelEquidecomposition.PM

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {A : Set X}

private def later (Z : ℕ → Set X) (i : ℕ) := ⋃ n : ℕ, Z (i+n)

private theorem later_bound {Z : ℕ → Set X} (fa : μ A ≠ ∞)
    (sub : ∀ i, Z i ⊆ A) (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hcost : ∀ i, μ.real (Z i) ≤ p i - p (i+1)) (i : ℕ) :
    μ.real (later Z i) ≤ p i - ⨅ j, p j := by
  have hfin (j : ℕ) : μ (Z j) ≠ ∞ := measure_ne_top_of_subset (sub j) fa
  have hl : BddBelow (range p) := ⟨0,by rintro _ ⟨j,rfl⟩; exact hp j⟩
  have hb : 0 ≤ p i - ⨅ j, p j := sub_nonneg.mpr (ciInf_le hl _)
  apply ENNReal.toReal_le_of_le_ofReal hb
  refine (measure_iUnion_le (fun n => Z (i+n))).trans ?_
  apply ENNReal.tsum_le_of_sum_range_le
  intro n
  have hnf : (∑ j ∈ Finset.range n, μ (Z (i+j))) ≠ ∞ :=
    ENNReal.sum_ne_top.mpr (fun _ _ => hfin _)
  rw [ENNReal.le_ofReal_iff_toReal_le hnf hb, ENNReal.toReal_sum (fun _ _ => hfin _)]
  calc
    _ ≤ ∑ j ∈ Finset.range n, (p (i+j) - p (i+(j+1))) :=
      Finset.sum_le_sum (fun j _ => hcost (i+j))
    _ = p i - p (i+n) := Finset.sum_range_sub' (fun j => p (i+j)) n
    _ ≤ _ := sub_le_sub_left (ciInf_le hl _) _

private theorem later_null {Z : ℕ → Set X} (fa : μ A ≠ ∞)
    (sub : ∀ i, Z i ⊆ A) (p : ℕ → ℝ)
    (hbound : ∀ i, μ.real (later Z i) ≤ p i - ⨅ j, p j) :
    μ (⋂ i, later Z i) = 0 := by
  have hfin (i : ℕ) : μ (later Z i) ≠ ∞ :=
    measure_ne_top_of_subset (iUnion_subset fun j => sub (i+j)) fa
  have h0 : μ (⋂ i, later Z i) ≠ ∞ :=
    measure_ne_top_of_subset (iInter_subset _ 0) (hfin 0)
  apply (measureReal_eq_zero_iff h0).mp
  refine le_antisymm ?_ measureReal_nonneg
  have h : μ.real (⋂ i, later Z i) + (⨅ j, p j) ≤ ⨅ j, p j := by
    refine le_ciInf (fun i => ?_)
    exact le_sub_iff_add_le.mp
      ((measureReal_mono (iInter_subset _ i) (hfin i)).trans (hbound i))
  exact le_of_add_le_add_right (h.trans_eq (zero_add _).symm)

omit [MeasurableSpace X] in
/-- Once there are no later edits, the value is independent of the
particular stage that certifies this fact. -/
private theorem stable_values {Z : ℕ → Set X} (f : ℕ → X → X)
    (agree : ∀ i, EqOn (f i) (f (i+1)) (A \ Z i))
    {x : X} {i j : ℕ} (hx : x ∈ A \ later Z i) (hij : i ≤ j) :
    f i x = f j x := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    refine ih.trans (agree j ⟨hx.1,?_⟩)
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
    exact fun h => hx.2 (mem_iUnion.mpr ⟨k,h⟩)

/-- Use a measurable search for a stage outside the tail. An arbitrary
fallback is allowed at points in every tail. -/
private theorem stable_choice {Z : ℕ → Set X}
    (hm : ∀ i, MeasurableSet (later Z i))
    (f : ℕ → X → X) (hf : ∀ i, Measurable (f i))
    (agree : ∀ i, EqOn (f i) (f (i+1)) (A \ Z i)) :
    ∃ g, Measurable g ∧ ∀ i, EqOn (f i) g (A \ later Z i) := by
  classical
  let ok := fun (i : ℕ) (x : X) => x ∉ later Z i ∨ x ∈ ⋂ j, later Z j
  have hok : ∀ x : X, ∃ i, ok i x := by
    intro x
    by_cases h : x ∈ ⋂ j, later Z j
    · exact ⟨0,Or.inr h⟩
    · obtain ⟨j,hj⟩ := not_forall.mp (mt mem_iInter.mpr h)
      exact ⟨j,Or.inl hj⟩
  have hm' (i : ℕ) : MeasurableSet {x | ok i x} :=
    (hm i).compl.union (MeasurableSet.iInter hm)
  refine ⟨fun x => f (Nat.find (hok x)) x, Measurable.find hf hm' hok,?_⟩
  intro i x hx
  let j := Nat.find (hok x)
  have hs : ok j x := Nat.find_spec (hok x)
  have hx' : x ∈ A \ later Z j :=
    ⟨hx.1,hs.resolve_right (fun h => hx.2 (mem_iInter.mp h i))⟩
  exact (stable_values f agree hx (le_max_left i j)).trans
    (stable_values f agree hx' (le_max_right i j)).symm


/-- Restricting every domain by the same exceptional null set does not
change any loss. After the restriction the domains are increasing, so
continuity from above computes the loss of the limiting domain. -/
private theorem loss_union (ha : MeasurableSet A) (fa : μ A ≠ ∞)
    {C D : ℕ → Set X} (mono : Monotone C) (hm : ∀ i, MeasurableSet (C i))
    (sub : ∀ i, C i ⊆ D i) (hn : ∀ i, μ (D i \ C i) = 0) :
    μ.real (A \ ⋃ i, C i) = ⨅ i, μ.real (A \ D i) := by
  have ht : Antitone (fun i => A \ C i) := by
    intro i j hij x hx
    exact ⟨hx.1,fun h => hx.2 (mono hij h)⟩
  have hfin (i : ℕ) : μ (A \ C i) ≠ ∞ :=
    measure_ne_top_of_subset sdiff_subset fa
  have hmeasure (i : ℕ) : μ (A \ D i) = μ (A \ C i) := by
    refine measure_eq_measure_of_null_sdiff
      (fun x hx => ⟨hx.1,fun h => hx.2 (sub i h)⟩) (measure_mono_null ?_ (hn i))
    intro x hx
    exact ⟨by by_contra he; exact hx.2 ⟨hx.1.1,he⟩,hx.1.2⟩
  have hlim := ht.measure_iInter
    (fun i => (ha.diff (hm i)).nullMeasurableSet) ⟨0,hfin 0⟩
  simp only [measureReal_def,sdiff_iUnion,hlim,ENNReal.toReal_iInf hfin,hmeasure]

variable {G : Type*} [Group G] [MulAction G X] {W : Finset G} {B : Set X}

/-- A sequence of partial matchings whose changes are paid for by a
nonnegative potential has a limiting partial matching. Every finite
stage differs from the limit on a set of measure at most its remaining
potential. The loss is exactly the infimum of the finite-stage losses. -/
theorem editLimit (ha : MeasurableSet A) (fa : μ A ≠ ∞)
    (M : ℕ → PM W A B) (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i)
    (h : ∀ i, Edit μ (M i) (M (i+1)) (p i - p (i+1))) :
    ∃ N : PM W A B, (∀ i, Edit μ (M i) N (p i - ⨅ j, p j)) ∧
      μ.real (A \ N.D) = ⨅ i, (M i).loss μ := by
  classical
  choose Z hm sub cost agree using fun i => (h i).2
  have mt (i : ℕ) : MeasurableSet (later Z i) :=
    MeasurableSet.iUnion fun j => hm (i+j)
  have tail := later_bound fa sub p hp cost
  obtain ⟨g,hg,value⟩ :=
    stable_choice mt (fun i => (M i).f) (fun i => (M i).mf.measurable) agree
  -- An exceptional point is either edited infinitely often or drops
  -- out of a matched domain. Both defects are null.
  let Bad := (⋂ i, later Z i) ∪ ⋃ i, ((M i).D \ (M (i+1)).D)
  have mb : MeasurableSet Bad := (MeasurableSet.iInter mt).union
    (MeasurableSet.iUnion fun i => (M i).md.diff (M (i+1)).md)
  have nb : μ Bad = 0 := measure_union_null
    (later_null fa sub p tail) (measure_iUnion_null fun i => (h i).1)
  let C := fun i => (M i).D \ Bad
  have mc (i : ℕ) : MeasurableSet (C i) := (M i).md.diff mb
  have mono : Monotone C := by
    apply monotone_nat_of_le_succ
    intro i x hx
    refine ⟨?_,hx.2⟩
    by_contra hn
    exact hx.2 (Or.inr (mem_iUnion.mpr ⟨i,hx.1,hn⟩))
  have nc (i : ℕ) : μ ((M i).D \ C i) = 0 := by
    refine measure_mono_null ?_ nb
    rintro x ⟨hx,hx'⟩
    exact of_not_not (fun hn => hx' ⟨hx,hn⟩)
  -- Every surviving point has a stage beyond which it belongs to
  -- every domain and its image has the final value.
  let D := ⋃ i, C i
  have eventual (x : X) (hx : x ∈ D) :
      ∃ n : ℕ, ∀ j ≥ n, x ∈ (M j).D ∧ (M j).f x = g x := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    have hx' : x ∉ ⋂ j, later Z j := fun ht => hi.2 (Or.inl ht)
    obtain ⟨k,hk⟩ := not_forall.mp (fun h0 => hx' (mem_iInter.mpr h0))
    have hgood : x ∈ A \ later Z k := ⟨(M i).da hi.1,hk⟩
    refine ⟨max i k,?_⟩
    intro j hj
    have hfix := stable_values (fun n => (M n).f) agree hgood
      ((le_max_right i k).trans hj)
    exact ⟨(mono ((le_max_left i k).trans hj) hi).1,hfix.symm.trans (value k hgood)⟩
  have da : D ⊆ A := iUnion_subset fun i => sdiff_subset.trans (M i).da
  have mg : Moves W D g := by
    refine ⟨hg,?_⟩
    intro x hx
    obtain ⟨i,hi⟩ := eventual x hx
    obtain ⟨hmem,he⟩ := hi i le_rfl
    rw [← he]
    exact (M i).mf.motion x hmem
  have gb : MapsTo g D B := by
    intro x hx
    obtain ⟨i,hi⟩ := eventual x hx
    obtain ⟨hmem,he⟩ := hi i le_rfl
    rw [← he]
    exact (M i).fb hmem
  have gi : InjOn g D := by
    intro x hx y hy he
    obtain ⟨i,hi⟩ := eventual x hx
    obtain ⟨j,hj⟩ := eventual y hy
    obtain ⟨hxm,hxe⟩ := hi (max i j) (le_max_left _ _)
    obtain ⟨hym,hye⟩ := hj (max i j) (le_max_right _ _)
    exact (M (max i j)).inj hxm hym (hxe.trans (he.trans hye.symm))
  let N : PM W A B := ⟨D,g,MeasurableSet.iUnion mc,da,mg,gb,gi⟩
  refine ⟨N,?_,loss_union ha fa mono mc (fun i => sdiff_subset) nc⟩
  intro i
  refine ⟨measure_mono_null ?_ (nc i), later Z i, mt i, iUnion_subset (fun j => sub (i+j)),
    tail i, value i⟩
  exact fun x hx => ⟨hx.1,fun hi => hx.2 (mem_iUnion.mpr ⟨i,hi⟩)⟩

end BorelEquidecomposition.PM
