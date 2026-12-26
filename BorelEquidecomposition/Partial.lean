module
public import BorelEquidecomposition.Classification
public import Mathlib.Analysis.Real.Sqrt
@[expose] public section
namespace BorelEquidecomposition
open Set Function MeasureTheory
open scoped Pointwise ENNReal
variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
structure PM (W : Finset G) (A B : Set X) where
  D : Set X
  f : X → X
  md : MeasurableSet D
  da : D ⊆ A
  mf : Moves W D f
  fb : MapsTo f D B
  inj : InjOn f D
namespace PM
variable {W : Finset G} {A B : Set X}

def R (M : PM W A B) := M.f '' M.D
noncomputable def loss (μ : Measure X) (M : PM W A B) : ℝ := μ.real (A \ M.D)

def Edit (μ : Measure X) (M N : PM W A B) (c : ℝ) : Prop :=
  μ (M.D \ N.D) = 0 ∧ ∃ Z : Set X, MeasurableSet Z ∧ Z ⊆ A ∧ μ.real Z ≤ c ∧ EqOn M.f N.f (A \ Z)

def V (M : PM W A B) : ℕ → Set X
  | 0 => ∅
  | n+1 => B ∩ motions W (A \ M.D ∪ (M.D ∩ M.f ⁻¹' M.V n))

def U (M : PM W A B) (n : ℕ) := A \ M.D ∪ (M.D ∩ M.f ⁻¹' M.V n)

theorem V_succ (M : PM W A B) (n : ℕ) : M.V (n+1) = B ∩ motions W (M.U n) := by rw [V]; rfl
theorem V_zero (M : PM W A B) : M.V 0 = ∅ := by rw [V]
theorem R_sub (M : PM W A B) : M.R ⊆ B := M.fb.image_subset
theorem mR [MeasurableConstSMul G X] [MeasurableEq X] (M : PM W A B) :
    MeasurableSet M.R := M.mf.image M.md
theorem mass [MeasurableConstSMul G X] [MeasurableEq X] (μ : Measure X)
    [SMulInvariantMeasure G X μ] (M : PM W A B) {D : Set X} (hd : D ⊆ M.D)
    (hm : MeasurableSet D) : μ (M.f '' D) = μ D := by
  have eq : Equidec W D (M.f '' D) :=
    ⟨M.f,M.mf.restrict hd,(M.inj.mono hd).bijOn_image⟩
  exact ((eq.partition hm).volume μ).symm


theorem V_sub (M : PM W A B) (n : ℕ) : M.V n ⊆ B := by
  cases n with
  | zero => rw [V_zero]; exact empty_subset _
  | succ n => rw [V_succ]; exact inter_subset_left

theorem U_sub (M : PM W A B) (n : ℕ) : M.U n ⊆ A :=
  union_subset sdiff_subset (inter_subset_left.trans M.da)

theorem monoV (M : PM W A B) : Monotone M.V := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => rw [V_zero]; exact empty_subset _
  | succ n ih =>
    rw [V_succ M (n+1), V_succ M n]
    refine inter_subset_inter (Subset.refl _) (motions_mono (Finset.Subset.refl _) ?_)
    exact union_subset_union (Subset.refl _) (inter_subset_inter (Subset.refl _) (preimage_mono ih))

theorem mV [MeasurableConstSMul G X] (M : PM W A B)
    (ha : MeasurableSet A) (hb : MeasurableSet B) (n : ℕ) : MeasurableSet (M.V n) := by
  induction n with
  | zero => rw [V_zero]; exact MeasurableSet.empty
  | succ n ih =>
    rw [V_succ]
    exact hb.inter (measurableSet_motions _ ((ha.diff M.md).union
      (M.md.inter (ih.preimage M.mf.measurable))))

theorem mU [MeasurableConstSMul G X] (M : PM W A B)
    (ha : MeasurableSet A) (hb : MeasurableSet B) (n : ℕ) : MeasurableSet (M.U n) :=
  (ha.diff M.md).union (M.md.inter ((M.mV ha hb n).preimage M.mf.measurable))

end PM
end BorelEquidecomposition
