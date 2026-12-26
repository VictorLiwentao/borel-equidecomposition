module

public import Mathlib.Analysis.Quaternion
public import Mathlib.Analysis.Normed.Field.UnitBall
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NoncommRing

/-!
# The six norm-five quaternions

The initial letter of a reduced word can be read off from its integral
product modulo five. No enumeration of residue classes is needed. If two
different initial letters were possible, their difference would annihilate
the product modulo five. Its squared norm is eight or sixteen, both units
modulo five.
-/

@[expose] public section
open Function
namespace BorelEquidecomposition.Angular.Free

abbrev Letter := Fin 6
abbrev Word := List Letter
abbrev ZQ := Quaternion ℤ

def bar : Letter → Letter := ![1,0,3,2,5,4]

def gen : Letter → ZQ :=
  ![⟨1,2,0,0⟩,⟨1,-2,0,0⟩,⟨1,0,2,0⟩,⟨1,0,-2,0⟩,⟨1,0,0,2⟩,⟨1,0,0,-2⟩]

lemma bar_bar : ∀ i, bar (bar i) = i := by decide

lemma gen_norm : ∀ i, Quaternion.normSq (gen i) = 5 := by decide

lemma gen_re : ∀ i, (gen i).re = 1 := by decide

lemma gen_star (i : Letter) : gen (bar i) = star (gen i) := by
  have he : ∀ j, (gen (bar j)).re = (star (gen j)).re ∧
      (gen (bar j)).imI = (star (gen j)).imI ∧
      (gen (bar j)).imJ = (star (gen j)).imJ ∧
      (gen (bar j)).imK = (star (gen j)).imK := by decide
  exact Quaternion.ext _ _ (he i).1 (he i).2.1 (he i).2.2.1 (he i).2.2.2

lemma gen_cancel (i : Letter) : gen (bar i) * gen i = 5 := by
  rw [gen_star, Quaternion.star_mul_self, gen_norm]
  exact Quaternion.coe_natCast 5

lemma gen_ne_zero (i : Letter) : gen i ≠ 0 := by
  apply Quaternion.normSq_ne_zero.mp
  rw [gen_norm]
  decide

lemma diff_norm : ∀ i j, i ≠ j →
    Quaternion.normSq (gen i - gen j) = 8 ∨ Quaternion.normSq (gen i - gen j) = 16 := by
  decide

def Bad (x : ZQ) := ∃ y : ZQ, x = 5 * y

lemma Bad.mul {x : ZQ} (hx : Bad x) (y : ZQ) : Bad (y * x) := by
  obtain ⟨z, rfl⟩ := hx
  refine ⟨y * z, ?_⟩
  rw [← mul_assoc, ← mul_assoc]
  exact congrArg (· * z) (Nat.cast_comm 5 y).symm

lemma Bad.sub {x y : ZQ} (hx : Bad x) (hy : Bad y) : Bad (x - y) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a - b, (mul_sub _ _ _).symm⟩

lemma bad_unique {x : ZQ} (hx : ¬ Bad x) {i j : Letter} (hi : Bad (gen i * x))
    (hj : Bad (gen j * x)) : i = j := by
  by_contra hne
  have h := (hi.sub hj).mul (star (gen i - gen j))
  rw [← sub_mul, ← mul_assoc, Quaternion.star_mul_self] at h
  have h16 : Bad (16 * x) := by
    rcases diff_norm i j hne with h8 | h16
    · rw [h8] at h
      change Bad (8 * x) at h
      convert h.mul 2 using 1
      noncomm_ring
    · rw [h16] at h
      change Bad (16 * x) at h
      exact h
  have h' := h16.sub (show Bad (5 * (3 * x)) from ⟨_, rfl⟩)
  rw [show (16 : ZQ) * x - 5 * (3 * x) = x by noncomm_ring] at h'
  exact hx h'


lemma good_re {x : ZQ} (h : x.re = 1) : ¬ Bad x := by
  rintro ⟨y, rfl⟩
  rw [← show ((5 : ℤ) : ZQ) = 5 from Quaternion.coe_natCast 5, Quaternion.re_mul] at h
  change (5 : ℤ) * y.re - 0 * y.imI - 0 * y.imJ - 0 * y.imK = 1 at h
  omega

def prodZ : Word → ZQ
  | [] => 1
  | i :: w => gen i * prodZ w

lemma prodZ_bar (i : Letter) (w : Word) : Bad (gen (bar i) * prodZ (i :: w)) := by
  refine ⟨prodZ w, ?_⟩
  rw [prodZ, ← mul_assoc, gen_cancel]

/-- A word is extended on its left. -/
def allowed : Word → Finset Letter
  | [] => Finset.univ
  | i :: _ => Finset.univ.erase (bar i)

def extend (w : Word) : Finset Word := (allowed w).image fun i => i :: w

def words : ℕ → Finset Word
  | 0 => {[]}
  | n+1 => (words n).biUnion extend

lemma cons_words {u : Word} {n : ℕ} (hu : u ∈ words (n+1)) :
    ∃ w ∈ words n, ∃ i ∈ allowed w, u = i :: w := by
  rw [words] at hu
  obtain ⟨w, hw, h⟩ := Finset.mem_biUnion.mp hu
  obtain ⟨i, hi, e⟩ := Finset.mem_image.mp h
  exact ⟨w, hw, i, hi, e.symm⟩

lemma prodZ_good {n : ℕ} {u : Word} (hu : u ∈ words n) : ¬ Bad (prodZ u) := by
  induction n generalizing u with
  | zero =>
    have e : u = [] := Finset.mem_singleton.mp hu
    rw [e, prodZ]
    exact good_re rfl
  | succ n ih =>
    obtain ⟨w, hw, i, hi, rfl⟩ := cons_words hu
    cases w with
    | nil => simpa [prodZ] using good_re (gen_re i)
    | cons j t =>
      intro h
      exact (Finset.mem_erase.mp hi).1 (bad_unique (ih hw) h (prodZ_bar j t))

lemma prodZ_inj (n : ℕ) : Set.InjOn prodZ ↑(words n) := by
  induction n with
  | zero =>
    intro x hx y hy _
    exact (Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm
  | succ n ih =>
    intro x hx y hy e
    obtain ⟨w, hw, i, hi, rfl⟩ := cons_words hx
    obtain ⟨t, ht, j, hj, rfl⟩ := cons_words hy
    have hji := prodZ_bar j t
    rw [← e] at hji
    have hb := bad_unique (prodZ_good hx) (prodZ_bar i w) hji
    have he : i = j := Involutive.injective bar_bar hb
    subst j
    exact congrArg (List.cons i) (ih hw ht (mul_left_cancel₀ (gen_ne_zero i) e))


lemma allowed_card {n : ℕ} {w : Word} (hw : w ∈ words n) :
    (allowed w).card = if n = 0 then 6 else 5 := by
  cases n with
  | zero =>
    rw [Finset.mem_singleton.mp hw, allowed]
    decide
  | succ n =>
    obtain ⟨_, _, _, _, rfl⟩ := cons_words hw
    simp [allowed, Finset.card_erase_of_mem]

lemma extend_disjoint (n : ℕ) : (↑(words n) : Set Word).PairwiseDisjoint extend := by
  intro w hw u hu hne
  apply Finset.disjoint_left.mpr
  intro v hv hv'
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨j, _, e⟩ := Finset.mem_image.mp hv'
  exact hne (List.cons.inj e).2.symm

lemma sum_words {V : Type*} [AddCommMonoid V] (f : Word → V) (n : ℕ) :
    ∑ u ∈ words (n+1), f u = ∑ w ∈ words n, ∑ i ∈ allowed w, f (i :: w) := by
  rw [words, Finset.sum_biUnion (extend_disjoint n)]
  refine Finset.sum_congr rfl ?_
  intro w _
  exact Finset.sum_image (fun i _ j _ e => (List.cons.inj e).1)

lemma sum_tail {V : Type*} [AddCommMonoid V] (f : Word → V) (n : ℕ) :
    ∑ u ∈ words (n+1), f u.tail =
      (if n = 0 then 6 else 5 : ℕ) • ∑ w ∈ words n, f w := by
  rw [sum_words, Finset.smul_sum]
  refine Finset.sum_congr rfl ?_
  intro w hw
  simp only [List.tail_cons, Finset.sum_const, allowed_card hw]

lemma card_words (n : ℕ) : (words (n+1)).card = 6 * 5^n := by
  have h := sum_tail (V := ℕ) (fun _ => 1)
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at h
  induction n with
  | zero => simpa [words] using h 0
  | succ n ih =>
    rw [h (n+1), ih, ite_eq_right (Nat.succ_ne_zero n), pow_succ]
    ring

end BorelEquidecomposition.Angular.Free
