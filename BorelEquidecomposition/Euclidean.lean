module

public import Mathlib.Analysis.Normed.Affine.Isometry
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Group.Action
public import Mathlib.Topology.MetricSpace.IsometricSMul
public import Mathlib.LinearAlgebra.Determinant

/-! # Direct Euclidean motions and volume

We use the usual volume on real Euclidean space with coordinates indexed
by Fin d. The acting group is the subgroup of affine isometries whose
linear part has determinant one. This includes every translation.
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace BorelEquidecomposition

/-- Real d-dimensional Euclidean space with its standard inner product. -/
abbrev Rn (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The kernel of the determinant of the linear part of a Euclidean isometry. -/
def directSubgroup (d : ℕ) : Subgroup (Rn d ≃ᵃⁱ[ℝ] Rn d) where
  carrier := {g | LinearEquiv.det g.toAffineEquiv.linear = 1}
  one_mem' := LinearEquiv.det_refl
  mul_mem' := by
    intro g h hg hh
    change LinearEquiv.det g.toAffineEquiv.linear = 1 at hg
    change LinearEquiv.det h.toAffineEquiv.linear = 1 at hh
    change LinearEquiv.det (h.toAffineEquiv.linear.trans g.toAffineEquiv.linear) = 1
    rw [LinearEquiv.det_trans,hg,hh,one_mul]
  inv_mem' := by
    intro g hg
    change LinearEquiv.det g.toAffineEquiv.linear = 1 at hg
    change LinearEquiv.det g.toAffineEquiv.linear.symm = 1
    rw [LinearEquiv.det_symm,map_inv,hg,inv_one]

/-- Orientation-preserving Euclidean motions, with multiplication by composition. -/
abbrev Direct (d : ℕ) := ↥(directSubgroup d)

namespace Direct

variable {d : ℕ}

instance : MulAction (Direct d) (Rn d) where
  smul g x := g.val x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem smul_apply (g : Direct d) (x : Rn d) : g • x = g.val x := rfl

instance : FaithfulSMul (Direct d) (Rn d) where
  eq_of_smul_eq_smul h := Subtype.ext (AffineIsometryEquiv.ext h)

instance : IsIsometricSMul (Direct d) (Rn d) where
  isometry_smul g := g.val.isometry

/-- Translation by a vector is a direct motion. -/
def translation (v : Rn d) : Direct d :=
  ⟨AffineIsometryEquiv.constVAdd ℝ (Rn d) v,LinearEquiv.det_refl⟩

@[simp]
theorem translation_smul (v x : Rn d) : translation v • x = v + x := rfl

instance : MulAction.IsPretransitive (Direct d) (Rn d) where
  exists_smul_eq x y := ⟨translation (y-x),by simp⟩

/-- Write a direct motion as a linear isometry followed by a translation. -/
theorem decompose (g : Direct d) (x : Rn d) :
    g • x = g.val.linearIsometryEquiv x + g • (0 : Rn d) := by
  simpa [smul_apply] using g.val.map_vadd (0 : Rn d) x

theorem det_one (g : Direct d) :
    LinearEquiv.det g.val.linearIsometryEquiv.toLinearEquiv = 1 :=
  g.property

theorem preservesVolume (g : Direct d) :
    MeasurePreserving (fun x : Rn d => g • x) volume volume := by
  have he : (fun x : Rn d => g • x) =
      (fun x : Rn d => x + g • (0 : Rn d)) ∘ g.val.linearIsometryEquiv :=
    funext (decompose g)
  rw [he]
  exact (measurePreserving_add_right volume _).comp
    g.val.linearIsometryEquiv.measurePreserving

instance : SMulInvariantMeasure (Direct d) (Rn d) volume where
  measure_preimage_smul g _ hs := (preservesVolume g).measure_preimage hs.nullMeasurableSet

end Direct

/-- Dilation is used only to conjugate a motion. The resulting motion is
again a direct isometry, since only the translation vector is scaled. -/
theorem conjugate_dilation {d : ℕ} (r : ℝ) (_hr : 0 < r) (g : Direct d) :
    ∃ h : Direct d, ∀ x : Rn d, h • (r • x) = r • (g • x) := by
  let v := g • (0 : Rn d)
  refine ⟨Direct.translation (r • v - v) * g,?_⟩
  intro x
  rw [mul_smul, Direct.translation_smul,Direct.decompose g (r • x),Direct.decompose g x,
    map_smul,smul_add]
  unfold v
  abel

end BorelEquidecomposition
