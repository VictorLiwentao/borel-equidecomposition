module

public import BorelEquidecomposition.RadialVolume
public import BorelEquidecomposition.Bridges
public import Mathlib.MeasureTheory.Measure.Hausdorff

/-! The common geometric calculation for the displacement and expansion estimates. -/
@[expose] public section
noncomputable section
namespace BorelEquidecomposition.Angular
open MeasureTheory Set Function Metric
open scoped ENNReal NNReal RealInnerProductSpace

def axis : E := EuclideanSpace.single 0 1

theorem norm_axis : ‖axis‖ = 1 := by simp [axis]
theorem axis_ne : axis ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_axis]; norm_num)
theorem meas_z : Measurable z := by unfold z; fun_prop

def ProjectionLaw : Prop :=
  (σ : Measure Ω).map z = (2:ℝ≥0∞)⁻¹ • (volume.restrict (Icc (-1:ℝ) 1))

theorem ProjectionLaw.ac (hz : ProjectionLaw) : (σ : Measure Ω).map z ≪ volume := by
  rw [show (σ : Measure Ω).map z = _ from hz]
  intro S hs
  rw [Measure.smul_apply,show volume.restrict (Icc (-1:ℝ) 1) S = 0 from
    le_antisymm (Measure.restrict_le_self S |>.trans hs.le) bot_le,smul_zero]

theorem norm_axis_add_sq (t : ℝ) (ω : Ω) :
    ‖axis + t • (ω : E)‖ ^ 2 = 1 + t^2 + (2*t) * z ω := by
  rw [norm_add_sq_real,norm_axis,norm_smul,unit,Real.norm_eq_abs,mul_one,sq_abs,
    real_inner_smul_right]
  simp only [axis,z,EuclideanSpace.inner_single_left,map_one,one_mul]
  ring

theorem ProjectionLaw.avoid (hz : ProjectionLaw) (x : E) :
    (σ : Measure Ω) ((fun ω => resample 0 (ω,x)) ⁻¹' {axis}) = 0 := by
  have h := hz.ac (Real.volume_singleton (a := 1))
  rw [Measure.map_apply meas_z (measurableSet_singleton _)] at h
  refine measure_mono_null (fun ω hω => ?_) h
  have e : dist (0:E) x • (ω:E) = axis := by simpa [resample] using hω
  have d := congrArg norm e
  rw [norm_smul,unit,mul_one,Real.norm_eq_abs,abs_of_nonneg dist_nonneg,norm_axis] at d
  rw [d,one_smul] at e
  change (ω:E) 0 = 1
  simp [e,axis]

theorem ProjectionLaw.radius (hz : ProjectionLaw) (x : E) (hx : x ∉ ({axis} : Set E)) :
    (σ : Measure Ω).map (fun ω => dist (0:E) (resample axis (ω,x))) ≪ volume := by
  have hd := dist_ne_zero.mpr (Ne.symm (show x ≠ axis from hx))
  refine Centres.radius_ac (F := fun r : ℝ => r^2) (u := 1 + dist axis x ^ 2)
    (v := 2 * dist axis x) ?_ meas_z hz.ac (by simp only [sq]; exact differentiable_id.mul differentiable_id) (mul_ne_zero two_ne_zero hd) ?_
  · exact measurable_const.dist ((meas_resample axis).comp measurable_prodMk_right)
  · intro ω
    rw [dist_zero_left]
    exact norm_axis_add_sq _ _

def shiftedRadius (t u : ℝ) := Real.sqrt (1 + t^2 + 2*t*u)

theorem shiftedRadius_meas (t : ℝ) : Measurable (shiftedRadius t) := by
  unfold shiftedRadius
  fun_prop

theorem norm_shift (t : ℝ) (ω : Ω) :
    ‖axis + t • (ω:E)‖ = shiftedRadius t (z ω) := by
  rw [shiftedRadius,← norm_axis_add_sq,Real.sqrt_sq (norm_nonneg _)]

/-- On the part of the source interval mapping back into the shell, the
square root is bounded away from its singular point. -/
theorem shift_lip {t : ℝ} (ht : t ∈ band) {S : Set ℝ}
    (hs : S ⊆ shiftedRadius t ⁻¹' band) :
    LipschitzOnWith 2 (shiftedRadius t) S := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have lo (a : ℝ) (ha : a ∈ S) : 1 ≤ shiftedRadius t a := (hs ha).1
  have sq (a : ℝ) (ha : a ∈ S) : shiftedRadius t a ^ 2 = 1 + t^2 + 2*t*a :=
    Real.sq_sqrt (Real.sqrt_pos.mp (lt_of_lt_of_le zero_lt_one (lo a ha))).le
  rw [Real.dist_eq,Real.dist_eq,NNReal.coe_ofNat]
  have ht0 : 0 ≤ t := zero_le_one.trans ht.1
  have he : (shiftedRadius t x - shiftedRadius t y) *
      (shiftedRadius t x + shiftedRadius t y) = (2*t) * (x-y) := by
    nlinarith only [sq x hx,sq y hy]
  have hh := congrArg abs he
  rw [abs_mul,abs_mul,abs_of_nonneg (by linarith [lo x hx,lo y hy] :
    0 ≤ shiftedRadius t x + shiftedRadius t y),abs_of_nonneg (by positivity : 0 ≤ 2*t)] at hh
  nlinarith [lo x hx,lo y hy,abs_nonneg (shiftedRadius t x - shiftedRadius t y),
    abs_nonneg (x-y),show t ≤ 3/2 from ht.2]

theorem shift_cover {t : ℝ} (ht : t ∈ band) {S : Set ℝ} :
    S ∩ band ⊆ shiftedRadius t '' ((shiftedRadius t ⁻¹' (S ∩ band)) ∩ Icc (-1:ℝ) 1) := by
  rintro r hr
  obtain ⟨ht₁,ht₂⟩ := ht
  obtain ⟨hr₁,hr₂⟩ := hr.2
  let u := (r^2 - (1+t^2)) / (2*t)
  have hp : 0 < 2*t := by linarith
  have he : shiftedRadius t u = r := by
    rw [shiftedRadius,show 1 + t^2 + 2*t*u = r^2 by
      rw [show 2*t*u = r^2 - (1+t^2) from mul_div_cancel₀ _ hp.ne']; ring]
    exact Real.sqrt_sq (by linarith)
  refine ⟨u,⟨show shiftedRadius t u ∈ S ∩ band by rwa [he],?_,?_⟩,he⟩
  · apply (le_div_iff₀ hp).mpr
    nlinarith
  · apply (div_le_iff₀ hp).mpr
    nlinarith

/-- Every radius in the shell places a uniformly positive density of
mass back on the whole radial interval after the unit translation. -/
theorem ProjectionLaw.lower (hz : ProjectionLaw) {t : ℝ} (ht : t ∈ band) :
    (volume : Measure ℝ).restrict band ≤
      (4 : ℝ≥0∞) • (σ : Measure Ω).map (fun ω : Ω => ‖axis + t • (ω:E)‖) := by
  refine Measure.le_iff.mpr fun S hS => ?_
  have hh : (fun ω : Ω => ‖axis + t • (ω:E)‖) = shiftedRadius t ∘ z :=
    funext (norm_shift t)
  let U := shiftedRadius t ⁻¹' (S ∩ band) ∩ Icc (-1:ℝ) 1
  have lip : LipschitzOnWith 2 (shiftedRadius t) U := shift_lip ht (fun _ h => h.1.2)
  have hbound : volume (shiftedRadius t '' U) ≤ 2 * volume U := by
    simpa using lip.hausdorffMeasure_image_le (show (0:ℝ) ≤ 1 by norm_num)
  rw [Measure.restrict_apply hS,Measure.smul_apply, smul_eq_mul,hh,
    ← Measure.map_map (shiftedRadius_meas _) meas_z,show (σ : Measure Ω).map z = _ from hz,
    Measure.map_apply (shiftedRadius_meas _) hS,Measure.smul_apply,smul_eq_mul,
    Measure.restrict_apply (hS.preimage (shiftedRadius_meas _)),← mul_assoc]
  have e : (4:ℝ≥0∞) * 2⁻¹ = 2 := by
    rw [show (4:ℝ≥0∞) = 2 * 2 by norm_num,mul_assoc,ENNReal.mul_inv_cancel (by norm_num)
      (by norm_num),mul_one]
  rw [e]
  exact (measure_mono (shift_cover ht)).trans (hbound.trans (mul_le_mul_right
    (measure_mono (show U ⊆ shiftedRadius t ⁻¹' S ∩ Icc (-1:ℝ) 1 from
       fun _ h => ⟨h.1.1,h.2⟩)) _))

end BorelEquidecomposition.Angular
