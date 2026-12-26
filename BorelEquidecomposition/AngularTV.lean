module

public import BorelEquidecomposition.AngularTVBound
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# One-centre TV displacement on the sphere

Each input point is replaced by uniform probability on a small ball.
This randomization fixes spherical probability, contracts displacement
under every rotation, and converges weakly to the original probability.
This also treats singular and atomic input measures.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Metric Filter
open scoped ENNReal RealInnerProductSpace

namespace BorelEquidecomposition.Angular
open Centres

private def size (r : ℝ) :=
  (σ : Measure Ω).real (ball (Classical.choice (nonempty_of_isProbabilityMeasure (σ : Measure Ω))) r)

private lemma act_iso (q : E ≃ₗᵢ[ℝ] E) : Isometry (act q) :=
  Isometry.of_dist_eq fun x y => q.dist_map (x : E) (y : E)

private lemma size_eq (r : ℝ) (x : Ω) : (σ : Measure Ω).real (ball x r) = size r := by
  let y := Classical.choice (nonempty_of_isProbabilityMeasure (σ : Measure Ω))
  let q := (ℝ ∙ ((x : E) - (y : E)))ᗮ.reflection
  have e : act q x = y := Subtype.ext (Submodule.reflection_sub ((unit x).trans (unit y).symm))
  have hp := (σ_inv q).measureReal_preimage
    (measurableSet_ball (x := act q x) (ε := r)).nullMeasurableSet
  rw [(act_iso q).preimage_ball, e] at hp
  exact hp

private lemma size_pos {r : ℝ} (hr : 0 < r) : 0 < size r := by
  have : (σ : Measure Ω).IsOpenPosMeasure :=
    Measure.isOpenPosMeasure_smul (volume : Measure E).toSphere
      (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
  exact ENNReal.toReal_pos (measure_ball_pos (σ : Measure Ω) _ hr).ne' (measure_ne_top _ _)

private def kernel (r : ℝ) (μ : Measure Ω) (x : Ω) : ℝ := μ.real (ball x r) / size r

private lemma kernel_meas (r : ℝ) (μ : Measure Ω) [IsFiniteMeasure μ] :
    Measurable (kernel r μ) := by
  have h : MeasurableSet {p : Ω × Ω | dist p.2 p.1 < r} :=
    measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const
  exact (measurable_measure_prodMk_left (ν := μ) h).ennreal_toReal.div_const _

private lemma kernel_swap (r : ℝ) (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (∫ x, kernel r μ x ∂ν) = ∫ y, kernel r ν y ∂μ := by
  let R := {p : Ω × Ω | dist p.2 p.1 < r}
  have hm : MeasurableSet R := measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const
  let w := R.indicator (1 : Ω × Ω → ℝ)
  have hi : Integrable w (ν.prod μ) := (integrable_const (1 : ℝ)).indicator hm
  have he (x : Ω) : (∫ y, w (x,y) ∂μ) = μ.real (ball x r) := by
    have eq : (fun y => w (x,y)) = (ball x r).indicator (1 : Ω → ℝ) := rfl
    rw [eq, integral_indicator_one measurableSet_ball]
  have he' (y : Ω) : (∫ x, w (x,y) ∂ν) = ν.real (ball y r) := by
    have eq : (fun x => w (x,y)) = (ball y r).indicator (1 : Ω → ℝ) := by
      ext x
      simp only [w, R, Set.indicator, mem_ofPred, mem_ball, Pi.one_apply, dist_comm y x]
    rw [eq, integral_indicator_one measurableSet_ball]
  unfold kernel
  rw [integral_div, integral_div]
  congr 1
  simpa only [he,he'] using (integral_prod w hi).symm.trans (integral_prod_symm w hi)

variable {r : ℝ}

private lemma kernel_nonneg (hr : 0 < r) (μ : Measure Ω) (x : Ω) :
    0 ≤ kernel r μ x := div_nonneg measureReal_nonneg (size_pos hr).le

private lemma kernel_bound (hr : 0 < r) (μ : ProbabilityMeasure Ω) (x : Ω) :
    kernel r (μ : Measure Ω) x ≤ 1 / size r :=
  div_le_div_of_nonneg_right
    ((measureReal_mono (subset_univ _)).trans_eq probReal_univ) (size_pos hr).le

private lemma kernel_integrable (hr : 0 < r) (μ : ProbabilityMeasure Ω) :
    Integrable (kernel r (μ : Measure Ω)) (σ : Measure Ω) := by
  refine Integrable.of_bound (kernel_meas _ _).aestronglyMeasurable (1 / size r)
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (kernel_nonneg hr _ _)]
  exact kernel_bound hr μ x

private lemma kernel_uniform (hr : 0 < r) (x : Ω) : kernel r (σ : Measure Ω) x = 1 := by
  rw [kernel, size_eq, div_self (size_pos hr).ne']

private def smooth (hr : 0 < r) (μ : ProbabilityMeasure Ω) : ProbabilityMeasure Ω :=
  ⟨(σ : Measure Ω).withDensity (fun x => ENNReal.ofReal (kernel r (μ : Measure Ω) x)), ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (kernel_integrable hr μ)
        (Eventually.of_forall (kernel_nonneg hr _)), kernel_swap]
    simp only [kernel_uniform hr, integral_const, probReal_univ, one_smul, ENNReal.ofReal_one]⟩⟩

private lemma smooth_density (hr : 0 < r) (μ : ProbabilityMeasure Ω)
    (D : Set Ω) (hD : MeasurableSet D) :
    (smooth hr μ : Measure Ω).real D = ∫ x in D, kernel r (μ : Measure Ω) x ∂(σ : Measure Ω) := by
  exact (withDensity_real_apply _ hD).trans (integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall (kernel_nonneg hr _)) (kernel_meas _ _).aestronglyMeasurable).symm

private lemma smooth_uniform (hr : 0 < r) : smooth hr σ = σ := by
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext
  intro D hD
  have hd := smooth_density hr σ D hD
  simp only [kernel_uniform hr, integral_const, smul_eq_mul, mul_one,
    measureReal_restrict_apply MeasurableSet.univ, univ_inter] at hd
  simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    using congrArg ENNReal.ofReal hd

private lemma kernel_test_le (hr : 0 < r) (D : Set Ω) (x : Ω) :
    kernel r ((σ : Measure Ω).restrict D) x ≤ 1 := by
  rw [kernel, div_le_iff₀ (size_pos hr), one_mul, measureReal_restrict_apply measurableSet_ball]
  exact (measureReal_mono inter_subset_left).trans_eq (size_eq _ _)

private lemma smooth_apply (hr : 0 < r) (μ : ProbabilityMeasure Ω)
    (D : Set Ω) (hD : MeasurableSet D) :
    (smooth hr μ : Measure Ω).real D =
      ∫ x, kernel r ((σ : Measure Ω).restrict D) x ∂(μ : Measure Ω) := by
  rw [smooth_density hr μ D hD, kernel_swap]

private lemma kernel_rotate (g : Rot) (D : Set Ω) (hD : MeasurableSet D) (x : Ω) :
    kernel r ((σ : Measure Ω).restrict ((g • ·) ⁻¹' D)) x =
      kernel r ((σ : Measure Ω).restrict D) (g • x) := by
  let T : Ω → Ω := (g • ·)
  have hi : MeasurePreserving T (σ : Measure Ω) (σ : Measure Ω) :=
    σ_inv g.val.val.linearIsometryEquiv
  have hiso : Isometry T := act_iso g.val.val.linearIsometryEquiv
  have h := hi.measureReal_preimage
    ((measurableSet_ball (x := T x) (ε := r)).inter hD).nullMeasurableSet
  rw [preimage_inter, hiso.preimage_ball] at h
  unfold kernel
  rw [measureReal_restrict_apply measurableSet_ball, measureReal_restrict_apply measurableSet_ball]
  exact congrArg (· / size r) h

private lemma smooth_shift_le (hr : 0 < r) (μ : ProbabilityMeasure Ω) (g : Rot) :
    tv (smooth hr μ) ((smooth hr μ).map (g • ·)) ≤ tv μ (μ.map (g • ·)) := by
  obtain ⟨D, hD, he⟩ := tv_event (smooth hr μ) ((smooth hr μ).map (g • ·))
  have hg := measurable_const_smul (α := Ω) g
  have hm := kernel_meas r ((σ : Measure Ω).restrict D)
  have h := tv_unit_test μ (μ.map (g • ·)) _ hm (kernel_nonneg hr _) (kernel_test_le hr D)
  rw [ProbabilityMeasure.toMeasure_map, integral_map hg.aemeasurable hm.aestronglyMeasurable] at h
  have hmap : ((smooth hr μ).map (g • ·) : Measure Ω).real D =
      (smooth hr μ : Measure Ω).real ((g • ·) ⁻¹' D) := by
    rw [measureReal_def, ProbabilityMeasure.toMeasure_map, Measure.map_apply hg hD]
    rfl
  rw [he, hmap, smooth_apply hr μ D hD, smooth_apply hr μ _ (hg hD)]
  simp only [kernel_rotate g D hD]
  exact h

private lemma smooth_support (hr : 0 < r) (μ : ProbabilityMeasure Ω)
    (D U : Set Ω) (hD : MeasurableSet D) (hU : MeasurableSet U)
    (hu : thickening r D ⊆ U) :
    (smooth hr μ : Measure Ω).real D ≤ (μ : Measure Ω).real U := by
  rw [smooth_apply hr μ D hD, ← integral_indicator_one hU]
  have hi : Integrable (kernel r ((σ : Measure Ω).restrict D)) (μ : Measure Ω) := by
    refine Integrable.of_bound (kernel_meas _ _).aestronglyMeasurable 1
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (kernel_nonneg hr _ _)]
    exact kernel_test_le hr D x
  refine integral_mono hi ((integrable_const (1 : ℝ)).indicator hU) fun x => ?_
  by_cases hx : x ∈ U
  · rw [indicator_of_mem hx]
    exact kernel_test_le hr D x
  have he : ball x r ∩ D = ∅ := by
    apply eq_empty_of_forall_notMem
    intro y hy
    exact hx (hu (mem_thickening_iff.mpr ⟨y,hy.2,dist_comm x y ▸ mem_ball.mp hy.1⟩))
  rw [indicator_of_notMem hx, kernel, measureReal_restrict_apply measurableSet_ball, he,
    measureReal_empty, zero_div]


private def radius (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)

private lemma radius_pos (n : ℕ) : 0 < radius n := by unfold radius; positivity

private lemma smooth_approximates : Approximates (fun n => smooth (radius_pos n)) := by
  intro μ F hF ε hε
  have hε' := (ENNReal.ofReal_pos.mpr hε).ne'
  obtain ⟨U,hfu,hu,hμ⟩ := F.exists_isOpen_lt_add (measure_ne_top (μ : Measure Ω) F) hε'
  have hμ' : (μ : Measure Ω).real U < (μ : Measure Ω).real F + ε := by
    have h := (ENNReal.toReal_lt_toReal (measure_ne_top _ U)
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ F, ENNReal.ofReal_ne_top⟩)).mpr hμ
    rwa [ENNReal.toReal_add (measure_ne_top _ F) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hε.le] at h
  obtain ⟨δ,hδ,hsub⟩ := hF.isCompact.exists_thickening_subset_open hu hfu
  have ht : Tendsto radius atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [ht.eventually (gt_mem_nhds hδ)] with n hn
  refine (smooth_support (radius_pos n) μ F U hF.measurableSet hu.measurableSet ?_).trans hμ'.le
  intro x hx
  obtain ⟨y,hy,e⟩ := mem_thickening_iff.mp hx
  exact hsub (mem_thickening_iff.mpr ⟨y,hy,e.trans hn⟩)

/-- Indicator expansion of spherical probability suffices for the angular
TV bound, including probabilities singular to surface measure. -/
theorem angular_tv {Q : Finset Rot} {κ : ℝ} (hk : 0 < κ)
    (h : ∀ S : Set Ω, MeasurableSet S →
      κ^2 * (σ : Measure Ω).real S * (1 - (σ : Measure Ω).real S) ≤ ∑ g ∈ Q,
      ((σ : Measure Ω).real (S \ (g • ·) ⁻¹' S) + (σ : Measure Ω).real ((g • ·) ⁻¹' S \ S)))
    (ν : ProbabilityMeasure Ω) :
    tv ν σ ≤ 2 / κ^2 * ∑ g ∈ Q, tv ν (ν.map (g • ·)) := by
  refine tv_limit_le smooth_approximates ν σ fun n => ?_
  rw [smooth_uniform (radius_pos n)]
  refine (angular_tv_bounded hk h _ (kernel (radius n) (ν : Measure Ω)) _
    (kernel_meas _ _) (kernel_nonneg (radius_pos n) _) (kernel_bound (radius_pos n) ν)
    (smooth_density (radius_pos n) ν)).trans ?_
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (fun g _ => smooth_shift_le (radius_pos n) ν g)) (by positivity)

end BorelEquidecomposition.Angular
