module

public import BorelEquidecomposition.Axis
public import BorelEquidecomposition.AngularGrowth

/-! Average at the origin, translate one unit, then average at the origin
again. On the shell this dominates a fixed multiple of ambient volume. -/
@[expose] public section
noncomputable section
namespace BorelEquidecomposition.Angular
open MeasureTheory Set Function Metric Centres
open scoped ENNReal NNReal Classical

theorem shell_compact : IsCompact shell := by
  have h : IsClosed shell := isClosed_Icc.preimage (continuous_norm (E := E))
  apply (isCompact_closedBall (0:E) (3/2)).of_isClosed_subset h
  exact fun x hx => mem_closedBall.mpr (by rw [dist_zero_right]; exact hx.2)

theorem shell_int : (interior shell).Nonempty := by
  have ho : IsOpen ((fun x : E => ‖x‖) ⁻¹' Ioo (1:ℝ) (3/2)) :=
    isOpen_Ioo.preimage continuous_norm
  refine ⟨(5/4:ℝ) • axis,interior_maximal (preimage_mono Ioo_subset_Icc_self) ho ?_⟩
  rw [mem_preimage,norm_smul,norm_axis,Real.norm_eq_abs]
  norm_num

theorem shell_resample (ω : Ω) (x : E) : resample 0 (ω,x) ∈ shell ↔ x ∈ shell := by
  simp [resample,shell,dist_zero_left,norm_smul]

theorem shell_rotation (Q : Finset Rot) :
    ∀ g ∈ Q.image (around 0), ∀ x ∈ shell, g • x ∈ shell := by
  intro g hg x hx
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hg
  have e : around 0 q • x = q.val • x := by
    have hz : Direct.translation (0:E) = 1 := by
      apply Subtype.ext; apply AffineIsometryEquiv.ext
      intro v
      change Direct.translation (0:E) • v = (1 : Direct 3) • v
      simp
    simp [around,hz]
  change ‖around 0 q • x‖ ∈ band
  rw [e,act_eq,LinearIsometryEquiv.norm_map]
  exact hx

def spread := avg σ (resample 0)

theorem spread_apply (ν : ProbabilityMeasure E) {F : Set E} (hf : MeasurableSet F) :
    (spread ν : Measure E) F = ∫⁻ x, slice F ‖x‖ ∂(ν : Measure E) := by
  change ((σ : Measure Ω).prod (ν : Measure E)).map (resample 0) F = _
  rw [Measure.map_apply (meas_resample _) hf, Measure.prod_apply_symm (meas_resample _ hf)]
  simp only [slice,preimage_preimage,resample,dist_zero_left, zero_add]

def shift : Direct 3 := Direct.translation axis

theorem shifted_spread (ν : ProbabilityMeasure E) {F : Set E} (hf : MeasurableSet F) :
    (spread ((spread ν).map (shift • ·)) : Measure E) F =
      ∫⁻ x, ∫⁻ ω : Ω, slice F ‖axis + ‖x‖ • (ω : E)‖ ∂(σ : Measure Ω) ∂(ν : Measure E) := by
  have mf : Measurable (fun x : E => slice F ‖x‖) := (slice_meas hf).comp measurable_norm
  have ms := measurable_const_smul (M := Direct 3) (α := E) shift
  rw [spread_apply _ hf,ProbabilityMeasure.toMeasure_map,lintegral_map mf ms]
  change (∫⁻ x, slice F ‖shift • x‖ ∂((σ : Measure Ω).prod (ν : Measure E)).map
    (resample 0)) = _
  have mg : Measurable (fun x : E => slice F ‖shift • x‖) := mf.comp ms
  rw [lintegral_map mg (meas_resample 0)]
  refine (lintegral_prod_symm _ (mg.comp (meas_resample 0)).aemeasurable).trans ?_
  simp only [comp_apply]
  simp only [shift,resample,dist_zero_left,zero_add,Direct.translation_smul]

theorem ProjectionLaw.lower_slice (hz : ProjectionLaw) {t : ℝ} (ht : t ∈ band)
    {F : Set E} (hf : MeasurableSet F) (hs : F ⊆ shell) :
    volume F ≤ 16 * area *
      (∫⁻ ω : Ω, slice F ‖axis + t • (ω:E)‖ ∂(σ : Measure Ω)) := by
  have hm : Measurable (fun ω : Ω => ‖axis + t • (ω:E)‖) := by fun_prop
  have le := lintegral_mono' (hz.lower ht) (le_refl (slice F))
  rw [lintegral_smul_measure,smul_eq_mul,lintegral_map (slice_meas hf) hm] at le
  refine (shell_bound hf hs).trans ((mul_le_mul_right le _).trans_eq ?_)
  ring

theorem ProjectionLaw.mixing (hz : ProjectionLaw) :
    ∃ c : ℝ, 0 < c ∧ ∀ ν : ProbabilityMeasure E, (ν : Measure E) shellᶜ = 0 →
      ∀ F ⊆ shell, MeasurableSet F → c * (volume : Measure E).real F ≤
      (spread ((spread ν).map (shift • ·)) : Measure E).real F := by
  have hp : 0 < (16 * area).toReal :=
    ENNReal.toReal_pos (mul_ne_zero (by norm_num) area_ne)
      (ENNReal.mul_ne_top (by norm_num) area_fin)
  refine ⟨_,inv_pos.mpr hp,?_⟩
  intro ν hν F hs hf
  rw [inv_mul_le_iff₀ hp,measureReal_def,measureReal_def,shifted_spread ν hf,← ENNReal.toReal_mul]
  apply ENNReal.toReal_mono
  · rw [← shifted_spread ν hf]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) area_fin) (measure_ne_top _ _)
  rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by norm_num) area_fin)]
  have eq : volume F = ∫⁻ _x, volume F ∂(ν : Measure E) := by simp
  refine eq.trans_le (lintegral_mono_ae ?_)
  filter_upwards [ae_iff.mpr hν] with x hx
  exact hz.lower_slice (t := ‖x‖) hx hf hs

theorem ProjectionLaw.expands (hz : ProjectionLaw) {κ : ℝ} (hk : 0 < κ) {Q : Finset Rot}
    (control : OneCentre spread (Q.image (around 0)) κ) :
    DomainExpansion (Direct 3) volume shell := by
  have hp : 0 < volume shell :=
    (isOpen_interior.measure_pos volume shell_int).trans_le (measure_mono interior_subset)
  have hf := shell_compact.measure_lt_top (μ := volume) |>.ne
  exact DomainExpansion.of_angular (meas_resample 0) shell_compact.measurableSet hf
    (ENNReal.toReal_pos hp.ne' hf) shell_resample (shell_rotation Q) hk control shift hz.mixing

end BorelEquidecomposition.Angular
