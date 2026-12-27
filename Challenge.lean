module
public import Mathlib.Analysis.Normed.Affine.Isometry
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Borel equidecomposition in Euclidean space of dimension at least three

Two bounded Borel sets in `ℝ^d` with nonempty interiors and equal volume can be cut into finitely
many Borel pieces that correspond under orientation-preserving rigid motions. The partitions are
exact, so no null set is left over. Grabowski, Máthé and Pikhurko (*Measurable equidecompositions
for group actions with an expansion property*, 2022) proved this with Lebesgue measurable pieces
and asked for Borel pieces in Section 9. Marks (*Measurable graph combinatorics*, 2023, Section 4)
records the question for `d = 3`.

* `borel_equidecomposition`: the answer to the question, for every `d ≥ 3`.
* `common_motions`: one finite set of motions works for all pairs with common outer and inner radii.
* `classification`: the exact condition for equidecomposability when the first set is admissible.
* `uniform_motions`: one finite set of motions works for all pairs with a common covering bound.

`MeasurableSet` on Euclidean space means Borel, and `volume` is Lebesgue measure.
-/

@[expose] public noncomputable section
namespace EuclideanEquidecomposition
open MeasureTheory Metric Set

/-- Euclidean space `ℝ^d` with its usual inner product. -/
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- An orientation-preserving rigid motion of `ℝ^d`, that is, an affine isometry `x ↦ U x + b`
whose linear part `U` has determinant one. Translations are included. -/
abbrev Motion (d : ℕ) :=
  {g : Space d ≃ᵃⁱ[ℝ] Space d // LinearEquiv.det g.toAffineEquiv.linear = 1}

variable {d : ℕ}

/-- `Equidecomposable W A B` means that `A` and `B` are Borel equidecomposable by motions from the
finite set `W`. There is a Borel set `P g` for each motion `g` in `W`, possibly empty. The sets
`P g` are pairwise disjoint with union exactly `A`, and the moved sets `g (P g)` are pairwise
disjoint with union exactly `B`. Pieces moved by the same motion can be joined, so one piece for
each motion is no restriction. -/
def Equidecomposable (W : Finset (Motion d)) (A B : Set (Space d)) : Prop :=
  ∃ P : W → Set (Space d),
    (∀ g, MeasurableSet (P g)) ∧
    (Pairwise fun g h => Disjoint (P g) (P h)) ∧ (⋃ g, P g) = A ∧
    (Pairwise fun g h => Disjoint (g.1.1 '' P g) (h.1.1 '' P h)) ∧ (⋃ g, g.1.1 '' P g) = B

/-- The union of the copies `g A` over the motions `g` in the finite set `T`. -/
def copies (T : Finset (Motion d)) (A : Set (Space d)) : Set (Space d) :=
  ⋃ g ∈ T, g.1 '' A

/-- A set is admissible if its closure is compact and finitely many copies of it under motions
cover a nonempty open set. Every bounded set with nonempty interior is admissible, but an
admissible set can have empty interior. -/
def Admissible (A : Set (Space d)) : Prop :=
  IsCompact (closure A) ∧ ∃ T : Finset (Motion d), (interior (copies T A)).Nonempty

/-- **Borel equidecomposition.** Let `d ≥ 3`. Any two bounded Borel sets in `ℝ^d` with nonempty
interiors and equal volume are Borel equidecomposable by finitely many orientation-preserving rigid
motions. No condition is imposed on the boundaries of the sets. -/
theorem borel_equidecomposition (hd : 3 ≤ d) {A B : Set (Space d)}
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (bA : Bornology.IsBounded A) (bB : Bornology.IsBounded B)
    (iA : (interior A).Nonempty) (iB : (interior B).Nonempty) (h : volume A = volume B) :
    ∃ W : Finset (Motion d), Equidecomposable W A B := by
  sorry

/-- **A common set of motions.** Let `d ≥ 3` and fix radii `R` and `ρ > 0`. There is one finite
set `W` of motions such that any two Borel sets of equal volume are equidecomposable by motions from
`W`, provided both lie in the closed ball of radius `R` about the origin and each contains some open
ball of radius `ρ`. The set `W` is chosen before the two sets. The pieces depend on them. -/
theorem common_motions (hd : 3 ≤ d) (R : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ W : Finset (Motion d), ∀ A B : Set (Space d), MeasurableSet A → MeasurableSet B →
      A ⊆ closedBall 0 R → B ⊆ closedBall 0 R →
      (∃ a, ball a ρ ⊆ A) → (∃ b, ball b ρ ⊆ B) →
      volume A = volume B → Equidecomposable W A B := by
  sorry

/-- **Classification.** Let `d ≥ 3`, let `A` be an admissible Borel set in `ℝ^d` and let `B` be any
Borel set. Then `A` and `B` are Borel equidecomposable by finitely many motions if and only if `B`
is admissible and has the same volume as `A`. -/
theorem classification (hd : 3 ≤ d) {A B : Set (Space d)}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (cA : Admissible A) :
    (∃ W : Finset (Motion d), Equidecomposable W A B) ↔ Admissible B ∧ volume A = volume B := by
  sorry

/-- **Uniformity under a covering bound.** Let `d ≥ 3`, let `K` be a compact set in `ℝ^d` with
nonempty interior and let `T` be a finite set of motions. There is one finite set `W` of motions
such that any two Borel sets `A, B ⊆ K` of equal volume are equidecomposable by motions from `W`,
provided the copies of `A` under `T` cover `K` and so do the copies of `B`. -/
theorem uniform_motions (hd : 3 ≤ d) {K : Set (Space d)} (hK : IsCompact K)
    (iK : (interior K).Nonempty) (T : Finset (Motion d)) :
    ∃ W : Finset (Motion d), ∀ A B : Set (Space d), MeasurableSet A → MeasurableSet B →
      A ⊆ K → B ⊆ K → K ⊆ copies T A → K ⊆ copies T B →
      volume A = volume B → Equidecomposable W A B := by
  sorry

end EuclideanEquidecomposition
