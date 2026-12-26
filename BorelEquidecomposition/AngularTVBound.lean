module

public import BorelEquidecomposition.SphereBase
public import BorelEquidecomposition.ThresholdCentres

/-!
# Angular displacement of a bounded density

Integrate indicator expansion over the superlevel sets of a density.
The comparison event for a rotation can be chosen independently of the
level, allowing the final integral to be estimated by total variation.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace BorelEquidecomposition.Angular
open Centres

private lemma layers (ρ : ProbabilityMeasure Ω) (f : Ω → ℝ) (M : ℝ) (hf : Measurable f) (hn : ∀ x, 0 ≤ f x)
    (hb : ∀ x, f x ≤ M) (D : Set Ω) :
    Integrable (fun t : ℝ => (ρ : Measure Ω).real ({x | t ≤ f x} ∩ D))
      (volume.restrict (Ioc 0 M)) ∧
    (∫ t in Ioc 0 M, (ρ : Measure Ω).real ({x | t ≤ f x} ∩ D)) =
      ∫ x in D, f x ∂(ρ : Measure Ω) := by
  let R := {p : ℝ × Ω | p.1 ≤ f p.2}
  have hm : MeasurableSet R := measurableSet_le measurable_fst (hf.comp measurable_snd)
  let w := R.indicator (1 : ℝ × Ω → ℝ)
  let uM := volume.restrict (Ioc 0 M)
  let s := (ρ : Measure Ω).restrict D
  have hi : Integrable w (uM.prod s) := (integrable_const (1 : ℝ)).indicator hm
  have he (t : ℝ) : (∫ x, w (t,x) ∂s) = (ρ : Measure Ω).real ({x | t ≤ f x} ∩ D) := by
    have hset : MeasurableSet {x | t ≤ f x} := measurableSet_le measurable_const hf
    have eq : (fun x => w (t,x)) = {x | t ≤ f x}.indicator (1 : Ω → ℝ) := rfl
    rw [eq, integral_indicator_one hset, measureReal_restrict_apply hset]
  have he' (x : Ω) : (∫ t, w (t,x) ∂uM) = f x := by
    have eq : (fun t => w (t,x)) = (Iic (f x)).indicator (1 : ℝ → ℝ) := rfl
    have hs : Iic (f x) ∩ Ioc 0 M = Ioc 0 (f x) := by
      ext t
      exact ⟨fun h => ⟨h.2.1,h.1⟩, fun h => ⟨h.2,h.1,h.2.trans (hb x)⟩⟩
    rw [eq, integral_indicator_one measurableSet_Iic, measureReal_restrict_apply measurableSet_Iic,
      hs, Real.volume_real_Ioc, sub_zero, max_eq_left (hn x)]
  constructor
  · simpa only [he] using hi.integral_prod_left
  · simpa only [he, he'] using (integral_prod w hi).symm.trans (integral_prod_symm w hi)

private def comparison (f : Ω → ℝ) (g : Rot) := {x | f (g⁻¹ • x) ≤ f x}

private lemma measurable_comparison {f : Ω → ℝ} (hf : Measurable f) (g : Rot) :
    MeasurableSet (comparison f g) :=
  measurableSet_le (hf.comp (measurable_const_smul g⁻¹)) hf

private lemma layer_shift {f : Ω → ℝ} (hf : Measurable f) (g : Rot) (t : ℝ) :
    let S := {x | t ≤ f x}
    let D := comparison f g
    (σ : Measure Ω).real (S \ (g • ·) ⁻¹' S) + (σ : Measure Ω).real ((g • ·) ⁻¹' S \ S) =
      2 * ((σ : Measure Ω).real (S ∩ D) - (σ : Measure Ω).real (S ∩ (g • ·) ⁻¹' D)) := by
  intro S D
  let T : Ω → Ω := (g • ·)
  have hi : MeasurePreserving T (σ : Measure Ω) (σ : Measure Ω) :=
    σ_inv g.val.val.linearIsometryEquiv
  have hS : MeasurableSet S := measurableSet_le measurable_const hf
  have hD : MeasurableSet D := measurable_comparison hf _
  have ha : (σ : Measure Ω).real (S \ T ⁻¹' S) = (σ : Measure Ω).real (T ⁻¹' S \ S) := by
    have h₁ := measureReal_sdiff_add_inter (μ := (σ : Measure Ω)) (s := S) (hi.measurable hS)
    have h₂ := measureReal_sdiff_add_inter (μ := (σ : Measure Ω)) (s := T ⁻¹' S) hS
    rw [hi.measureReal_preimage hS.nullMeasurableSet, inter_comm] at h₂
    exact add_right_cancel (h₁.trans h₂.symm)
  have he (x : Ω) : x ∈ T ⁻¹' D ↔ f x ≤ f (g • x) := by
    change f (g⁻¹ • (g • x)) ≤ f (g • x) ↔ _
    rw [inv_smul_smul]
  have hsub : S ∩ T ⁻¹' D ⊆ T ⁻¹' (S ∩ D) := by
    intro x hx
    exact ⟨le_trans (show t ≤ f x from hx.1) ((he x).mp hx.2), hx.2⟩
  have heq : T ⁻¹' (S ∩ D) \ (S ∩ T ⁻¹' D) = T ⁻¹' S \ S := by
    ext x
    constructor
    · exact fun hx => ⟨hx.1.1,fun h => hx.2 ⟨h,hx.1.2⟩⟩
    · rintro ⟨h₁,h₂⟩
      have hx : f x < t := lt_of_not_ge h₂
      exact ⟨⟨h₁, (he x).mpr (hx.le.trans h₁)⟩,fun h => h₂ h.1⟩
  have h := measureReal_sdiff (μ := (σ : Measure Ω)) hsub (hS.inter (hi.measurable hD))
  rw [heq, hi.measureReal_preimage (hS.inter hD).nullMeasurableSet] at h
  rw [ha, h, two_mul]

/-- Indicator expansion implies the displacement estimate for each
probability with a nonnegative bounded measurable density. -/
theorem angular_tv_bounded {Q : Finset Rot} {κ : ℝ} (hk : 0 < κ)
    (h : ∀ S : Set Ω, MeasurableSet S →
      κ^2 * (σ : Measure Ω).real S * (1 - (σ : Measure Ω).real S) ≤ ∑ g ∈ Q,
      ((σ : Measure Ω).real (S \ (g • ·) ⁻¹' S) + (σ : Measure Ω).real ((g • ·) ⁻¹' S \ S)))
    (ν : ProbabilityMeasure Ω) (f : Ω → ℝ) (M : ℝ) (hf : Measurable f)
    (hn : ∀ x, 0 ≤ f x) (hb : ∀ x, f x ≤ M)
    (hd : ∀ S : Set Ω, MeasurableSet S → (ν : Measure Ω).real S = ∫ x in S, f x ∂(σ : Measure Ω)) :
    tv ν σ ≤ 2 / κ^2 * ∑ g ∈ Q, tv ν (ν.map (g • ·)) := by
  obtain ⟨D,hD,he⟩ := tv_event ν σ
  let m := (σ : Measure Ω)
  let J := fun (U : Set Ω) (t : ℝ) => m.real ({x | t ≤ f x} ∩ U)
  let uM := volume.restrict (Ioc 0 M)
  have hi (U : Set Ω) : Integrable (J U) uM := (layers σ f M hf hn hb U).1
  have hj (U : Set Ω) (hU : MeasurableSet U) : (∫ t, J U t ∂uM) = (ν : Measure Ω).real U :=
    (layers σ f M hf hn hb U).2.trans (hd U hU).symm
  let L := fun t => κ^2 * (J D t - m.real D * J univ t)
  let R := fun (g : Rot) t => 2 * (J (comparison f g) t - J ((g • ·) ⁻¹' comparison f g) t)
  have hL : Integrable L uM := ((hi D).sub ((hi univ).const_mul _)).const_mul _
  have hR (g : Rot) (_ : g ∈ Q) : Integrable (R g) uM := ((hi _).sub (hi _)).const_mul _
  have hstep (t : ℝ) : L t ≤ ∑ g ∈ Q, R g t := by
    let S := {x | t ≤ f x}
    have hS : MeasurableSet S := measurableSet_le measurable_const hf
    have hle : m.real S ≤ 1 :=
      (measureReal_mono (subset_univ S)).trans_eq probReal_univ
    have hd₁ := measureReal_mono (μ := m) (show S ∩ D ⊆ S from inter_subset_left)
    have hd₂ := measureReal_mono (μ := m) (show S ∩ D ⊆ D from inter_subset_right)
    refine le_trans ?_ ((h S hS).trans_eq (Finset.sum_congr rfl fun g _ => layer_shift hf g t))
    change κ^2 * (m.real (S ∩ D) - m.real D * m.real (S ∩ univ)) ≤ κ^2 * m.real S * (1 - m.real S)
    rw [inter_univ, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hd₁ (sub_nonneg.mpr hle))
    rw [mul_sub, mul_one]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right hd₂ measureReal_nonneg) _
  have hmain := integral_mono hL (integrable_finsetSum Q hR) hstep
  rw [integral_finsetSum Q hR] at hmain
  have il : (∫ t, L t ∂uM) = κ^2 * ((ν : Measure Ω).real D - m.real D) := by
    unfold L
    rw [integral_const_mul, integral_sub (hi D) ((hi univ).const_mul _), integral_const_mul,
      hj D hD, hj univ MeasurableSet.univ, probReal_univ, mul_one]
  have ir (g : Rot) (_ : g ∈ Q) : (∫ t, R g t ∂uM) ≤ tv ν (ν.map (g • ·)) := by
    have hc := measurable_comparison hf g
    have hg := measurable_const_smul (α := Ω) g
    unfold R
    rw [integral_const_mul, integral_sub (hi _) (hi _), hj _ hc, hj _ (hg hc)]
    have htv := event_le ν (ν.map (g • ·)) hc
    simp only [measureReal_def, ProbabilityMeasure.toMeasure_map, Measure.map_apply hg hc] at htv
    exact htv
  rw [il] at hmain
  have hfinal := hmain.trans (Finset.sum_le_sum ir)
  rw [he, div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hk)]
  rw [mul_right_comm, mul_assoc]
  exact mul_le_mul_of_nonneg_left hfinal (by norm_num)

/-- The same threshold calculation for a test with values in the unit interval. -/
lemma tv_unit_test (μ ν : ProbabilityMeasure Ω) (f : Ω → ℝ) (hf : Measurable f)
    (hn : ∀ x, 0 ≤ f x) (hb : ∀ x, f x ≤ 1) :
    2 * ((∫ x, f x ∂(μ : Measure Ω)) - ∫ x, f x ∂(ν : Measure Ω)) ≤ tv μ ν := by
  obtain ⟨hi, ei⟩ := layers μ f 1 hf hn hb univ
  obtain ⟨hj, ej⟩ := layers ν f 1 hf hn hb univ
  simp only [inter_univ, Measure.restrict_univ] at hi ei hj ej
  rw [← ei, ← ej, ← integral_sub hi hj, ← integral_const_mul]
  refine (integral_mono ((hi.sub hj).const_mul 2)
    (integrable_const (tv μ ν)) (fun _ => event_le μ ν
    (measurableSet_le measurable_const hf))).trans_eq ?_
  rw [integral_const, measureReal_restrict_apply MeasurableSet.univ, univ_inter,
    Real.volume_real_Ioc, sub_zero, max_eq_left zero_le_one, one_smul]

end BorelEquidecomposition.Angular
