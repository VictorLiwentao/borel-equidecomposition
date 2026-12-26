module

public import BorelEquidecomposition.SphereBase
public import BorelEquidecomposition.ThresholdCentres

/-! The polar decomposition used in both the null-set and expansion arguments.
We use the same normalization of sphere area in both. -/
@[expose] public section
noncomputable section
namespace BorelEquidecomposition.Angular
open MeasureTheory Set Function Metric
open scoped ENNReal NNReal

def area : ℝ≥0∞ := (volume : Measure E).toSphere univ

theorem area_ne : area ≠ 0 := Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero _)
theorem area_fin : area ≠ ∞ := measure_ne_top _ _

def slice (F : Set E) (r : ℝ) : ℝ≥0∞ :=
  (σ : Measure Ω) ((fun ω : Ω => r • (ω : E)) ⁻¹' F)

theorem slice_meas {F : Set E} (hf : MeasurableSet F) : Measurable (slice F) := by
  have hm : Measurable (fun p : ℝ × Ω => p.1 • (p.2 : E)) := by fun_prop
  exact measurable_measure_prodMk_left (hf.preimage hm)

theorem polar_formula {F : Set E} (hf : MeasurableSet F) :
    volume F = ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (r^2) * (area * slice F r) := by
  let H := homeomorphUnitSphereProd E
  let μ := (volume : Measure E).toSphere
  let m := Measure.volumeIoiPow 2
  have mp : MeasurePreserving H.symm (μ.prod m) ((volume : Measure E).comap Subtype.val) := by
    have h := (volume : Measure E).measurePreserving_homeomorphUnitSphereProd
    rw [finrank_euclideanSpace_fin] at h
    exact h.symm H.toMeasurableEquiv
  let T := (fun p : Ω × Ioi (0:ℝ) => (p.2:ℝ) • (p.1:E)) ⁻¹' F
  have mt : MeasurableSet T := hf.preimage (by fun_prop)
  have hT : T = H.symm ⁻¹' (Subtype.val ⁻¹' F) := by
    ext p
    simp only [T,H,mem_preimage,homeomorphUnitSphereProd_symm_apply_coe]
  have id : μ.prod m T = volume F := by
    rw [hT,mp.measure_preimage (hf.preimage measurable_subtype_coe).nullMeasurableSet,
      comap_subtype_coe_apply (measurableSet_singleton _).compl,Subtype.image_preimage_coe,
      inter_comm]
    simpa [sdiff_eq] using measure_sdiff_null (s := F) (measure_singleton (μ := volume) (0:E))
  have hμ (r : Ioi (0:ℝ)) : μ ((fun x => (x,r)) ⁻¹' T) = area * slice F r := by
    change μ _ = area * (area⁻¹ • μ) ((fun ω : Ω => (r:ℝ) • (ω:E)) ⁻¹' F)
    rw [Measure.smul_apply,smul_eq_mul,← mul_assoc,ENNReal.mul_inv_cancel area_ne area_fin,one_mul]
    rfl
  rw [← id,Measure.prod_apply_symm mt]
  simp_rw [hμ]
  unfold m Measure.volumeIoiPow
  rw [lintegral_withDensity_eq_lintegral_mul _ (f := fun r : Ioi (0:ℝ) => ENNReal.ofReal (r.val ^ 2))
    (g := fun r : Ioi (0:ℝ) => area * slice F r) (by fun_prop)
    (measurable_const.mul ((slice_meas hf).comp measurable_subtype_coe))]
  exact lintegral_subtype_comap measurableSet_Ioi
    (fun r : ℝ => ENNReal.ofReal (r^2) * (area * slice F r))


/-- Almost every sphere sees zero angular measure of a null set. The
radius zero is placed in the exceptional set separately. -/
theorem polar_null (F : Set E) (hf : MeasurableSet F) (h : volume F = 0) :
    ∃ D : Set ℝ, MeasurableSet D ∧ volume D = 0 ∧ ∀ x : E, dist (0:E) x ∉ D →
      (σ : Measure Ω) ((fun a => resample 0 (a,x)) ⁻¹' F) = 0 := by
  let f (r : ℝ) := ENNReal.ofReal (r^2) * (area * slice F r)
  have mf : Measurable f := (by fun_prop : Measurable (fun r : ℝ => ENNReal.ofReal (r^2))).mul
    (measurable_const.mul (slice_meas hf))
  let Z := {r : ℝ | f r ≠ 0}
  have mz : MeasurableSet Z := (measurableSet_eq_fun mf measurable_const).compl
  have hz : volume (Z ∩ Ioi 0) = 0 := by
    rw [← Measure.restrict_apply mz]
    exact ae_iff.mp ((lintegral_eq_zero_iff mf).mp ((polar_formula hf).symm.trans h))
  refine ⟨{0} ∪ (Z ∩ Ioi 0),(measurableSet_singleton _).union (mz.inter measurableSet_Ioi),
    measure_union_null (measure_singleton _) hz,?_⟩
  intro x hx
  have hpos := lt_of_le_of_ne dist_nonneg
    (Ne.symm (show dist (0:E) x ≠ 0 from fun e => hx (Or.inl e)))
  have eq : f (dist (0:E) x) = 0 := by
    by_contra hn
    exact hx (Or.inr ⟨hn,hpos⟩)
  have hh := (mul_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left
    (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hpos)).ne')).resolve_left area_ne
  simpa only [slice,resample,zero_add] using hh

def band := Icc (1:ℝ) (3/2)

def shell := (fun x : E => ‖x‖) ⁻¹' band

theorem shell_bound {F : Set E} (hf : MeasurableSet F) (hsub : F ⊆ shell) :
    volume F ≤ 4 * area * ∫⁻ r in band, slice F r := by
  rw [polar_formula hf,← lintegral_const_mul _ (slice_meas hf),← lintegral_indicator
    (show MeasurableSet band from measurableSet_Icc)]
  apply le_trans _ (setLIntegral_le_lintegral (Ioi (0:ℝ)) _)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  by_cases h : r ∈ band
  · rw [Set.indicator_of_mem h, ← mul_assoc]
    have hu : ENNReal.ofReal (r^2) ≤ 4 := by
      have : r^2 ≤ 4 := by nlinarith [show r ≤ 3/2 from h.2,show 0 < r from hr]
      exact (ENNReal.ofReal_le_ofReal this).trans (by norm_num)
    gcongr
  · have hz : slice F r = 0 := by
      have e : (fun ω : Ω => r • (ω:E)) ⁻¹' F = ∅ := by
        apply eq_empty_of_forall_notMem
        intro ω hw
        have he : ‖r • (ω:E)‖ ∈ band := hsub hw
        rw [norm_smul,unit,mul_one,Real.norm_eq_abs,abs_of_pos hr] at he
        exact h he
      rw [slice,e,measure_empty]
    simp [hz]

end BorelEquidecomposition.Angular
