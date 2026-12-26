module

public import BorelEquidecomposition.Euclidean
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.GroupTheory.GroupAction.Basic

/-! The angular probability, rotations fixing the origin and changes of centre. -/
@[expose] public section
noncomputable section
open Set MeasureTheory Metric Function
open scoped ENNReal Pointwise
namespace BorelEquidecomposition.Angular
abbrev E := Rn 3
abbrev Ω := ↥(sphere (0 : E) 1)

def σ : ProbabilityMeasure Ω :=
  ⟨((volume : Measure E).toSphere univ)⁻¹ • (volume : Measure E).toSphere,
    ⟨by rw [Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel
      (Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero _)) (measure_ne_top _ _) ]⟩⟩

def z (ω : Ω) : ℝ := ω.val 0

@[simp] theorem unit (ω : Ω) : ‖(ω : E)‖ = 1 := mem_sphere_zero_iff_norm.mp ω.property

def act (q : E ≃ₗᵢ[ℝ] E) (x : Ω) : Ω :=
  ⟨q x,mem_sphere_zero_iff_norm.mpr (by rw [q.norm_map,unit])⟩

def resample (a : E) (p : Ω × E) : E := a + dist a p.2 • (p.1 : E)

theorem meas_resample (a : E) : Measurable (resample a) := by
  unfold resample
  apply Continuous.measurable
  fun_prop

abbrev Rot := ↥(MulAction.stabilizer (Direct 3) (0 : E))

theorem fixed (g : Rot) : g.val • (0:E) = 0 := g.property

theorem act_eq (g : Rot) (x : E) : g.val • x = g.val.val.linearIsometryEquiv x := by
  rw [Direct.decompose, fixed,add_zero]

instance : MulAction Rot Ω where
  smul g := act g.val.val.linearIsometryEquiv
  one_smul x := Subtype.ext (by change (1 : Rot).val.val.linearIsometryEquiv (x:E) = _
                                rw [← act_eq (1 : Rot)]; exact one_smul (Direct 3) _)
  mul_smul g h x := Subtype.ext (by
    change (g*h).val.val.linearIsometryEquiv (x:E) =
      g.val.val.linearIsometryEquiv (h.val.val.linearIsometryEquiv (x:E))
    rw [← act_eq, ← act_eq, ← act_eq,Subgroup.coe_mul,mul_smul])

theorem coe_act (g : Rot) (ω : Ω) : ((g • ω : Ω) : E) = g.val • (ω:E) :=
  (act_eq g ω).symm

instance : MeasurableConstSMul Rot Ω where
  measurable_const_smul g := (g.val.val.linearIsometryEquiv.continuous.comp
    continuous_subtype_val).subtype_mk (fun x => (g • x : Ω).property) |>.measurable

def around (a : E) (g : Rot) : Direct 3 :=
  Direct.translation a * g.val * (Direct.translation a)⁻¹

theorem around_injective (a : E) : Injective (around a) :=
  fun _ _ h => Subtype.ext (mul_left_cancel (mul_right_cancel h))

theorem around_apply (a : E) (g : Rot) (r : ℝ) (ω : Ω) :
    around a g • (a + r • (ω:E)) = a + r • ((g • ω : Ω):E) := by
  change around a g • (Direct.translation a • (r • (ω:E))) = _
  rw [around,mul_smul,inv_smul_smul,mul_smul,Direct.translation_smul,coe_act,
    act_eq,act_eq,map_smul]


theorem σ_inv (q : E ≃ₗᵢ[ℝ] E) : MeasurePreserving (act q) (σ : Measure Ω) (σ : Measure Ω) := by
  have hm : Measurable (act q) := by
    unfold act
    exact ((q.continuous.comp continuous_subtype_val).subtype_mk _).measurable
  refine ⟨hm,Measure.ext fun S hs => ?_⟩
  rw [Measure.map_apply hm hs]
  change ((volume : Measure E).toSphere univ)⁻¹ • (volume : Measure E).toSphere
    (act q ⁻¹' S) = ((volume : Measure E).toSphere univ)⁻¹ • (volume : Measure E).toSphere S
  rw [Measure.toSphere_apply' _ (hm hs),Measure.toSphere_apply' _ hs]
  have eq : Ioo (0:ℝ) 1 • ((↑) '' (act q ⁻¹' S) : Set E) =
      q ⁻¹' (Ioo (0:ℝ) 1 • ((↑) '' S : Set E)) := by
    ext x
    constructor
    · rintro ⟨r,hr,_,⟨w,hw,rfl⟩,rfl⟩
      exact ⟨r,hr,_,⟨act q w,hw,rfl⟩,(map_smul q r (w:E)).symm⟩
    · rintro ⟨r,hr,_,⟨w,hw,rfl⟩,e⟩
      have h : act q (act q.symm w) = w := Subtype.ext (q.apply_symm_apply _)
      refine ⟨r,hr,_,⟨act q.symm w,show act q (act q.symm w) ∈ S by rwa [h],rfl⟩,?_⟩
      exact q.injective (by rw [map_smul]; change r • q (q.symm (w:E)) = _; rwa [q.apply_symm_apply])
  rw [eq,q.measurePreserving.measure_preimage_emb q.toHomeomorph.measurableEmbedding]

end BorelEquidecomposition.Angular
