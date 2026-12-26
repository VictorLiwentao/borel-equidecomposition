module

public import BorelEquidecomposition.Euclidean
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Splitting off one Euclidean coordinate

The product coordinates preserve volume. A direct motion on the second
factor lifts to a direct motion of the whole space. An additional quarter
turn brings a second coordinate into the first position while preserving
the unit cube and the orientation.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace BorelEquidecomposition.Euclidean

/-- Separate coordinate zero and identify the remaining coordinates with
the lower-dimensional Euclidean space, preserving Lebesgue volume. -/
def split (d : ℕ) : Rn (d+1) ≃ᵐ ℝ × Rn d :=
  ((MeasurableEquiv.toLp 2 (Fin (d+1) → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0)).trans
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin d → ℝ)))

theorem split_preserving (d : ℕ) : MeasurePreserving (split d) volume volume :=
  ((MeasurePreserving.id (volume : Measure ℝ)).prod (PiLp.volume_preserving_toLp (Fin d))).comp
    ((volume_preserving_piFinSuccAbove (fun _ : Fin (d+1) => ℝ) 0).comp
      (PiLp.volume_preserving_ofLp (Fin (d+1))))

theorem split_fst (d : ℕ) (x : Rn (d+1)) : (split d x).1 = x 0 := rfl

theorem split_snd (d : ℕ) (x : Rn (d+1)) (i : Fin d) : (split d x).2 i = x i.succ := by
  change x ((0 : Fin (d+1)).succAbove i) = _
  rw [Fin.zero_succAbove]

def splitLin (d : ℕ) : Rn (d+1) ≃ₗ[ℝ] ℝ × Rn d where
  toEquiv := (split d).toEquiv
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem continuous_split (d : ℕ) : Continuous (split d) :=
  (splitLin d).toLinearMap.continuous_of_finiteDimensional

theorem continuous_split_symm (d : ℕ) : Continuous (split d).symm :=
  (splitLin d).symm.toLinearMap.continuous_of_finiteDimensional

theorem norm_sq_split (d : ℕ) (x : Rn (d+1)) :
    ‖x‖^2 = ‖(split d x).1‖^2 + ‖(split d x).2‖^2 := by
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ,EuclideanSpace.norm_sq_eq,split_fst]
  simp only [split_snd]

/-- Closed cube with side length two. -/
def cube (d : ℕ) : Set (Rn d) := {x | ∀ i, |x i| ≤ 1}

theorem split_cube (d : ℕ) (x : Rn (d+1)) :
    x ∈ cube (d+1) ↔ |(split d x).1| ≤ 1 ∧ (split d x).2 ∈ cube d := by
  simp only [cube, mem_ofPred_eq, Fin.forall_fin_succ, split_fst, split_snd]

theorem det_product {U V : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {e : U ≃ₗ[ℝ] U} {f : V ≃ₗ[ℝ] V} (he : LinearEquiv.det e = 1) (hf : LinearEquiv.det f = 1) :
    LinearEquiv.det (e.prodCongr f) = 1 := by
  apply Units.ext
  rw [LinearEquiv.coe_det, LinearEquiv.coe_prodCongr, LinearMap.det_prodMap,
    ← LinearEquiv.coe_det, ← LinearEquiv.coe_det, he, hf, Units.val_one, one_mul]

def liftLin (d : ℕ) (g : Direct d) : Rn (d+1) ≃ₗ[ℝ] Rn (d+1) :=
  ((splitLin d).trans ((LinearEquiv.refl ℝ ℝ).prodCongr
    g.val.linearIsometryEquiv.toLinearEquiv)).trans (splitLin d).symm

theorem split_liftLin (d : ℕ) (g : Direct d) (x : Rn (d+1)) :
    split d (liftLin d g x) =
      ((split d x).1, g.val.linearIsometryEquiv (split d x).2) :=
  (split d).apply_symm_apply _

def liftRot (d : ℕ) (g : Direct d) : Direct (d+1) := by
  have hn (x : Rn (d+1)) : ‖liftLin d g x‖ = ‖x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sq_split, norm_sq_split d x, split_liftLin, LinearIsometryEquiv.norm_map]
  let e : Rn (d+1) ≃ₗᵢ[ℝ] Rn (d+1) := ⟨liftLin d g,hn⟩
  refine ⟨e.toAffineIsometryEquiv, ?_⟩
  change LinearEquiv.det (liftLin d g) = 1
  exact (LinearEquiv.det_conj _ (splitLin d).symm).trans
    (det_product LinearEquiv.det_refl (Direct.det_one g))

/-- Act in each slice with the same direct motion. -/
def lift (d : ℕ) (g : Direct d) : Direct (d+1) :=
  Direct.translation ((split d).symm (0,g • 0)) * liftRot d g

theorem split_lift (d : ℕ) (g : Direct d) (x : Rn (d+1)) :
    split d (lift d g • x) = ((split d x).1, g • (split d x).2) := by
  rw [lift,mul_smul,Direct.translation_smul]
  change splitLin d ((splitLin d).symm (0,g • 0) + liftLin d g x) = _
  rw [map_add,LinearEquiv.apply_symm_apply]
  change (0,g • (0:Rn d)) + split d (liftLin d g x) = _
  rw [split_liftLin,Direct.decompose g (split d x).2]
  ext <;> simp [add_comm]

/-- Coordinates grouped as the first plane and its orthogonal complement. -/
def firstTwo (d : ℕ) : Rn (d+2) ≃ₗ[ℝ] (ℝ × ℝ) × Rn d :=
  ((splitLin (d+1)).trans ((LinearEquiv.refl ℝ ℝ).prodCongr (splitLin d))).trans
    (LinearEquiv.prodAssoc ℝ ℝ ℝ (Rn d)).symm

theorem norm_sq_firstTwo (d : ℕ) (x : Rn (d+2)) :
    ‖x‖^2 = ‖(firstTwo d x).1.1‖^2 + (‖(firstTwo d x).1.2‖^2 + ‖(firstTwo d x).2‖^2) := by
  rw [norm_sq_split (d+1) x,norm_sq_split d]
  rfl

theorem cube_firstTwo (d : ℕ) (x : Rn (d+2)) :
    x ∈ cube (d+2) ↔ |(firstTwo d x).1.1| ≤ 1 ∧ |(firstTwo d x).1.2| ≤ 1 ∧
      (firstTwo d x).2 ∈ cube d := by
  rw [split_cube (d+1) x,split_cube d]
  rfl

def turn : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) where
  toFun x := (x.2,-x.1)
  invFun x := (-x.2,x.1)
  left_inv x := by simp
  right_inv x := by simp
  map_add' x y := by simp [add_comm]
  map_smul' c x := by simp

theorem det_turn : LinearEquiv.det turn = 1 := by
  let e := LinearEquiv.finTwoArrow ℝ ℝ
  rw [← LinearEquiv.det_conj turn e.symm]
  apply Units.ext
  rw [LinearEquiv.coe_det,← LinearMap.det_toMatrix',Matrix.det_fin_two]
  simp only [LinearMap.toMatrix'_apply]
  change ((Pi.single 0 1 : Fin 2 → ℝ) 1) * (-(Pi.single 1 1 : Fin 2 → ℝ) 0) -
    ((Pi.single 1 1 : Fin 2 → ℝ) 1) * (-(Pi.single 0 1 : Fin 2 → ℝ) 0) = 1
  simp

def turnLin (d : ℕ) : Rn (d+2) ≃ₗ[ℝ] Rn (d+2) :=
  ((firstTwo d).trans (turn.prodCongr (LinearEquiv.refl ℝ (Rn d)))).trans (firstTwo d).symm

theorem firstTwo_turn (d : ℕ) (x : Rn (d+2)) :
    firstTwo d (turnLin d x) = (((firstTwo d x).1.2,-(firstTwo d x).1.1),(firstTwo d x).2) :=
  (firstTwo d).apply_symm_apply _

def turnDirect (d : ℕ) : Direct (d+2) := by
  have hn (x : Rn (d+2)) : ‖turnLin d x‖ = ‖x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sq_firstTwo, norm_sq_firstTwo d x, firstTwo_turn]
    simp only [norm_neg]
    ring
  let e : Rn (d+2) ≃ₗᵢ[ℝ] Rn (d+2) := ⟨turnLin d,hn⟩
  refine ⟨e.toAffineIsometryEquiv, ?_⟩
  change LinearEquiv.det (turnLin d) = 1
  exact (LinearEquiv.det_conj _ (firstTwo d).symm).trans
    (det_product det_turn LinearEquiv.det_refl)

/-- A quarter-turn of the first two coordinates, leaving the others fixed. -/
def swapEnds : (d : ℕ) → [NeZero d] → Direct (d+1)
  | 0, h => False.elim (h.out rfl)
  | d+1, _ => turnDirect d

theorem swap_first (d : ℕ) [NeZero d] (x : Rn (d+1)) :
    (split d (swapEnds d • x)).1 = (split d x).2 0 := by
  cases d with
  | zero => exact False.elim (NeZero.ne 0 rfl)
  | succ d => exact congrArg (fun p => p.1.1) (firstTwo_turn d x)

theorem swap_cube (d : ℕ) [NeZero d] (x : Rn (d+1)) :
    swapEnds d • x ∈ cube (d+1) ↔ x ∈ cube (d+1) := by
  cases d with
  | zero => exact False.elim (NeZero.ne 0 rfl)
  | succ d =>
    change turnLin d x ∈ cube (d+2) ↔ _
    rw [cube_firstTwo,cube_firstTwo d x,firstTwo_turn]
    simp only [abs_neg]
    exact and_left_comm

end BorelEquidecomposition.Euclidean
