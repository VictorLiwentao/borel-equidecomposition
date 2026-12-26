module

public import BorelEquidecomposition.SphereBase
public import BorelEquidecomposition.ThresholdCentres

/-!
# From the angular estimate to Euclidean total variation

The proof uses a finite shell decomposition for compact/open test pairs.
This avoids constructing measurable choices of Hahn sets for a continuum
of conditional measures. Only finitely many angular probabilities occur
at each precision. The atom at the centre is handled separately.
-/

@[expose] public section
noncomputable section
open Set Function MeasureTheory Metric
open scoped ENNReal Classical

namespace BorelEquidecomposition.Angular
open Centres

namespace Lift

def directionOff (a : E) (x : ↥({a} : Set E)ᶜ) : Ω :=
    ⟨‖x.val - a‖⁻¹ • (x.val - a), mem_sphere_zero_iff_norm.mpr (by
      have hn : x.val - a ≠ 0 := sub_ne_zero.mpr x.property
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)])⟩

/-- A total direction map. The chosen value at the centre is never tested. -/
def direction (a x : E) : Ω :=
  if h : x ∈ ({a} : Set E)ᶜ then directionOff a ⟨x, h⟩
  else Classical.choice (nonempty_of_isProbabilityMeasure (σ : Measure Ω))

lemma meas_direction (a : E) : Measurable (direction a) := by
  unfold direction
  refine Measurable.dite (f := directionOff a) (g := fun _ =>
    Classical.choice (nonempty_of_isProbabilityMeasure (σ : Measure Ω))) ?_ ?_
    (measurableSet_singleton a).compl
  · unfold directionOff
    apply Measurable.subtype_mk
    fun_prop
  · exact measurable_const

lemma recon (a x : E) : a + dist a x • (direction a x : E) = x := by
  by_cases h : x = a
  · simp [h]
  have hd := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  rw [direction, dite_eq_left (show x ∈ ({a} : Set E)ᶜ from h), dist_eq_norm_sub']
  change a + ‖x - a‖ • ‖x - a‖⁻¹ • (x - a) = x
  rw [smul_inv_smul₀ hd, add_sub_cancel]

lemma radius (a : E) {r : ℝ} (hr : 0 ≤ r) (ω : Ω) :
    dist a (a + r • (ω:E)) = r := by
  rw [dist_self_add_right, norm_smul, unit, Real.norm_eq_abs, abs_of_nonneg hr, mul_one]

lemma direction_ray (a : E) {r : ℝ} (hr : 0 < r) (ω : Ω) :
    direction a (a + r • (ω:E)) = ω := by
  apply Subtype.ext
  apply smul_right_injective E hr.ne'
  apply add_left_cancel (a := a)
  simpa only [radius a hr.le ω] using recon a (a + r • (ω:E))

lemma radial (a : E) (g : Rot) (x : E) : dist a (around a g • x) = dist a x := by
  rw [← recon a x, around_apply, radius a dist_nonneg, radius a dist_nonneg]

lemma equivariant (a : E) (g : Rot) {x : E} (hx : x ≠ a) :
    direction a (around a g • x) = g • direction a x := by
  have hp := dist_pos.mpr (Ne.symm hx)
  rw [← recon a x, around_apply, direction_ray _ hp, direction_ray _ hp]

lemma ray_dist (a : E) (r s : ℝ) (ω : Ω) :
    dist (a + r • (ω:E)) (a + s • (ω:E)) = dist r s := by
  rw [dist_add_left, dist_eq_norm_sub, ← sub_smul, norm_smul, unit, mul_one,
    dist_eq_norm_sub]


/-- The angular law on a shell, allowing zero-mass shells. -/
lemma exists_law (a : E) (μ : ProbabilityMeasure E) (B : Set E) :
    ∃ ν : ProbabilityMeasure Ω, ∀ D : Set Ω, MeasurableSet D →
      (μ : Measure E).real B * (ν : Measure Ω).real D =
        (μ : Measure E).real (direction a ⁻¹' D ∩ B) := by
  let m := (μ : Measure E)
  by_cases h0 : m B = 0
  · refine ⟨σ, fun D _ => ?_⟩
    have hz : m (direction a ⁻¹' D ∩ B) = 0 := measure_mono_null inter_subset_right h0
    change m.real B * _ = m.real _
    simp [measureReal_def, h0, hz]
  let ν : ProbabilityMeasure Ω :=
    ⟨(m B)⁻¹ • (m.restrict B).map (direction a), ⟨by
      rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply (meas_direction a)
        MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ,
        ENNReal.inv_mul_cancel h0 (measure_ne_top _ _)]⟩⟩
  refine ⟨ν, fun D hd => ?_⟩
  change (m B).toReal * (((m B)⁻¹ • (m.restrict B).map (direction a) : Measure Ω) D).toReal =
    (m (direction a ⁻¹' D ∩ B)).toReal
  rw [← ENNReal.toReal_mul, Measure.smul_apply, smul_eq_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel h0 (measure_ne_top _ _), one_mul,
    Measure.map_apply (meas_direction a) hd, Measure.restrict_apply (meas_direction a hd)]

lemma real_map {X : Type*} [MeasurableSpace X] {f : X → X} (hf : Measurable f)
    (μ : ProbabilityMeasure X) {D : Set X} (hd : MeasurableSet D) :
    (μ.map f : Measure X).real D = (μ : Measure X).real (f ⁻¹' D) := by
  rw [ProbabilityMeasure.toMeasure_map, measureReal_def, Measure.map_apply hf hd]
  rfl


/-- Pull an angular Hahn set back to a shell, exactly preserving its discrepancy
after multiplication by the shell mass. -/
lemma local_witness (a : E) (μ : ProbabilityMeasure E) (R : Set ℝ)
    (hr : MeasurableSet R) (hz : 0 ∉ R) (ν : ProbabilityMeasure Ω)
    (law : ∀ D : Set Ω, MeasurableSet D →
      (μ : Measure E).real (dist a ⁻¹' R) * (ν : Measure Ω).real D =
        (μ : Measure E).real (direction a ⁻¹' D ∩ (dist a ⁻¹' R)))
    (g : Rot) :
    ∃ F : Set E, MeasurableSet F ∧ F ⊆ dist a ⁻¹' R ∧
      (μ : Measure E).real (dist a ⁻¹' R) * tv ν (ν.map (g • ·)) =
        2 * ((μ : Measure E).real F - (μ.map (around a g • ·) : Measure E).real F) := by
  obtain ⟨D, hd, hD⟩ := tv_event ν (ν.map (g • ·))
  let F := direction a ⁻¹' D ∩ (dist a ⁻¹' R)
  have hf : MeasurableSet F :=
    (meas_direction a hd).inter ((measurable_const.dist measurable_id) hr)
  have eq : (around a g • ·) ⁻¹' F =
      direction a ⁻¹' ((g • ·) ⁻¹' D) ∩ (dist a ⁻¹' R) := by
    ext x
    change (direction a (around a g • x) ∈ D ∧ dist a (around a g • x) ∈ R) ↔
      (g • direction a x ∈ D ∧ dist a x ∈ R)
    rw [radial]
    by_cases hx : x = a
    · simp [hx, hz]
    rw [equivariant a g hx]
  refine ⟨F, hf, inter_subset_right, ?_⟩
  rw [hD, real_map (measurable_const_smul g) ν hd,
      real_map (measurable_const_smul (around a g)) μ hf, eq, mul_left_comm, mul_sub,
      law D hd, law _ (measurable_const_smul g hd)]

lemma avg_lower (a : E) (μ : ProbabilityMeasure E) {D : Set Ω} {B U : Set E}
    (hu : MeasurableSet U) (h : ∀ ω ∈ D, ∀ x ∈ B, resample a (ω,x) ∈ U) :
    (μ : Measure E).real B * (σ : Measure Ω).real D ≤
      (avg σ (resample a) μ : Measure E).real U := by
  change _ ≤ (((σ : Measure Ω).prod (μ : Measure E)).map (resample a)).real U
  rw [measureReal_def (μ := Measure.map _ _), Measure.map_apply (meas_resample a) hu,
      ← measureReal_def, mul_comm, ← measureReal_prod_prod]
  exact measureReal_mono (fun ⟨ω,x⟩ hx => h ω hx.1 x hx.2)

def Good (a : E) (μ : ProbabilityMeasure E) (C U : Set E) (Q : Finset Rot)
    (c : ℝ) (B : Set E) : Prop :=
    ∃ F : Rot → Set E, (∀ g, MeasurableSet (F g) ∧ F g ⊆ B) ∧
      2 * ((μ : Measure E).real (C ∩ B) - (avg σ (resample a) μ : Measure E).real (U ∩ B)) ≤
      c * ∑ g ∈ Q, 2 * ((μ : Measure E).real (F g) -
        (μ.map (around a g • ·) : Measure E).real (F g))

variable {a : E} {μ : ProbabilityMeasure E} {C U : Set E} {Q : Finset Rot} {c : ℝ}

lemma Good.union (hc : MeasurableSet C) (hu : MeasurableSet U) {B B' : Set E}
    (hm : MeasurableSet B') (hd : Disjoint B B')
    (h : Good a μ C U Q c B) (h' : Good a μ C U Q c B') :
    Good a μ C U Q c (B ∪ B') := by
  obtain ⟨F, hf, hf'⟩ := h
  obtain ⟨J, hj, hj'⟩ := h'
  refine ⟨fun g => F g ∪ J g, fun g => ⟨(hf g).1.union (hj g).1,
    union_subset_union (hf g).2 (hj g).2⟩, ?_⟩
  rw [inter_union_distrib_left, inter_union_distrib_left,
    measureReal_union (hd.mono inter_subset_right inter_subset_right) (hc.inter hm),
    measureReal_union (hd.mono inter_subset_right inter_subset_right) (hu.inter hm)]
  rw [show ∀ (x y z w : ℝ), 2 * (x + y - (z + w)) =
      2 * (x - z) + 2 * (y - w) by intros; ring]
  refine (add_le_add hf' hj').trans (le_of_eq ?_)
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  rw [measureReal_union (hd.mono (hf g).2 (hj g).2) (hj g).1,
      measureReal_union (hd.mono (hf g).2 (hj g).2) (hj g).1]
  ring


end Lift
end BorelEquidecomposition.Angular
