module

public import BorelEquidecomposition.Split
public import BorelEquidecomposition.CylinderGrowth
public import Mathlib.Tactic.Tauto

/-!
# Independence under a quarter-turn

Inside the cube the two cylinder tests examine different coordinates.
Splitting off the first coordinate gives four rectangles whose volumes
give the independence identity, without dividing by the volume of a slice.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Metric

namespace BorelEquidecomposition.Euclidean

theorem cube_eq_rect (d : ℕ) :
    cube (d+1) = split d ⁻¹' (Icc (-1 : ℝ) 1 ×ˢ cube d) := by
  ext x
  rw [split_cube,abs_le]
  rfl

theorem compact_cube (d : ℕ) : IsCompact (cube d) := by
  induction d with
  | zero => exact Set.subsingleton_of_subsingleton.finite.isCompact
  | succ d ih =>
    have h := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).prod ih
    have e : (split d).symm '' (Icc (-1:ℝ) 1 ×ˢ cube d) =
        split d ⁻¹' (Icc (-1:ℝ) 1 ×ˢ cube d) :=
      (split d).toEquiv.image_symm_eq_preimage _
    rw [cube_eq_rect,← e]
    exact h.image (continuous_split_symm d)

theorem interior_cube (d : ℕ) : (interior (cube d)).Nonempty := by
  refine ⟨0,mem_interior_iff_mem_nhds.mpr (mem_nhds_iff.mpr ⟨1,zero_lt_one,?_⟩)⟩
  intro x hx i
  rw [← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le x i).trans (mem_ball_zero_iff.mp hx).le

theorem split_rect_volume (d : ℕ) (S : Set ℝ) (T : Set (Rn d)) :
    volume.real (split d ⁻¹' (S ×ˢ T)) = volume.real S * volume.real T := by
  rw [measureReal_def,(split_preserving d).measure_preimage_emb (split d).measurableEmbedding]
  exact measureReal_prod_prod S T

/-- The loss of mass when testing the same cylinder in two coordinate
directions is precisely its Bernoulli variance times the cube volume. -/
theorem independent_turn (d : ℕ) [NeZero d] {D : Set ℝ} (hm : MeasurableSet D) :
    let P := cube (d+1)
    let C := P ∩ (fun x => (split d x).1) ⁻¹' D
    (volume : Measure (Rn (d+1))).real (C \ (swapEnds d • ·) ⁻¹' C) * volume.real P =
      volume.real C * (volume.real P - volume.real C) := by
  intro P C
  let I := Icc (-1 : ℝ) 1
  let T := (swapEnds d • ·) ⁻¹' C
  let B := cube d \ (fun y : Rn d => y 0) ⁻¹' D
  have eP : P = split d ⁻¹' (I ×ˢ cube d) := cube_eq_rect d
  have eC : C = split d ⁻¹' ((I ∩ D) ×ˢ cube d) := by
    ext x
    change x ∈ P ∧ (split d x).1 ∈ D ↔
      ((split d x).1 ∈ I ∧ (split d x).1 ∈ D) ∧ (split d x).2 ∈ cube d
    rw [eP,mem_preimage,mem_prod]
    tauto
  have eT (x : Rn (d+1)) : x ∈ T ↔ x ∈ P ∧ (split d x).2 0 ∈ D := by
    change swapEnds d • x ∈ cube (d+1) ∧ (split d (swapEnds d • x)).1 ∈ D ↔ _
    rw [swap_cube,swap_first]
  have ePT : P \ T = split d ⁻¹' (I ×ˢ B) := by
    ext x
    change x ∈ P ∧ x ∉ T ↔ (split d x).1 ∈ I ∧ (split d x).2 ∈ cube d ∧ (split d x).2 0 ∉ D
    rw [eT,eP,mem_preimage,mem_prod]
    tauto
  have eCT : C \ T = split d ⁻¹' ((I ∩ D) ×ˢ B) := by
    ext x
    change (x ∈ P ∧ (split d x).1 ∈ D) ∧ x ∉ T ↔
      ((split d x).1 ∈ I ∧ (split d x).1 ∈ D) ∧ (split d x).2 ∈ cube d ∧ (split d x).2 0 ∉ D
    rw [eT,eP,mem_preimage,mem_prod]
    tauto
  have hC : MeasurableSet C := (compact_cube _).measurableSet.inter
    ((measurable_fst.comp (split d).measurable) hm)
  have hT : MeasurableSet T := measurable_const_smul (swapEnds d) hC
  have hsub : T ⊆ P := fun x hx => ((eT x).mp hx).1
  have hvol : volume.real (P \ T) = volume.real P - volume.real C := by
    rw [measureReal_sdiff hsub hT (compact_cube _).measure_lt_top.ne]
    have h : volume.real T = volume.real C := by
      unfold T
      rw [measureReal_def,measure_preimage_smul]
      rfl
    rw [h]
  change volume.real (C \ T) * volume.real P = _
  rw [← hvol,eCT,ePT,eP,eC]
  simp only [split_rect_volume]
  ring

end BorelEquidecomposition.Euclidean
