module

public import BorelEquidecomposition.Scale
public import BorelEquidecomposition.Repair

/-!
# Recovering a displacement bound from fields on compact sets

For a probability giving an invariant set mass at least one half, one
can lose a small fraction of that mass by cutting down to a compact set.
The incoming and outgoing terms are uniformly bounded there and on the
remainder. Outside the invariant set both terms vanish after cutoff.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace BorelEquidecomposition.ProductGap
variable {X : Type*} [MeasurableSpace X] {M : ℝ}

lemma bounded_integrable (μ : Measure X) [IsFiniteMeasure μ]
    {f : X → ℝ} (hm : Measurable f) (hb : ∀ x, f x ∈ Icc 0 M) : Integrable f μ := by
  apply Integrable.of_bound hm.aestronglyMeasurable M
  exact Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hb x).1]
    exact (hb x).2

/-- Bounded nonnegative tests can be estimated using the positive part
of the signed difference of two finite measures. -/
lemma integral_sub_le_tv (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {f : X → ℝ} (hm : Measurable f) (hb : ∀ x, f x ∈ Icc 0 M) (hp : 0 ≤ M) :
    (∫ x, f x ∂μ) - (∫ x, f x ∂ν) ≤
    M * (μ.toSignedMeasure - ν.toSignedMeasure).totalVariation.real univ := by
  let D := μ.toSignedMeasure - ν.toSignedMeasure
  let J := D.toJordanDecomposition
  have he : μ + J.negPart = ν + J.posPart := by
    ext S hS
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    have h : μ.real S - ν.real S = J.posPart.real S - J.negPart.real S :=
      (Measure.toSignedMeasure_sub_apply hS).symm.trans (D.apply_eq_posPart_real_sub_negPart_real hS)
    rw [← measureReal_def, ← measureReal_def, measureReal_add_apply, measureReal_add_apply]
    linarith
  have hsum := integral_add_measure (bounded_integrable μ hm hb) (bounded_integrable J.negPart hm hb)
  rw [he, integral_add_measure (bounded_integrable ν hm hb) (bounded_integrable J.posPart hm hb)] at hsum
  have hlo : 0 ≤ ∫ x, f x ∂J.negPart := integral_nonneg (fun x => (hb x).1)
  have hhi : (∫ x, f x ∂J.posPart) ≤ ∫ _ : X, M ∂J.posPart :=
    integral_mono (bounded_integrable _ hm hb) (integrable_const _) (fun x => (hb x).2)
  rw [integral_const, smul_eq_mul] at hhi
  change _ ≤ M * (J.posPart + J.negPart).real univ
  rw [measureReal_add_apply]
  linarith [mul_nonneg hp (measureReal_nonneg (μ := J.negPart) (s := univ))]

section Cut

variable {G A : Type*} [Group G] [MulAction G X] [MeasurableConstSMul G X]
  {S : Finset A} {v : A → G} {C Y : Set X}

def Bound (S : Finset A) (M : ℝ) : ℝ := 1 / 4 / (1 + S.card * M)

lemma bound_pos (S : Finset A) (hp : 0 ≤ M) : 0 < Bound S M := by
  unfold Bound
  positivity


omit [MeasurableConstSMul G X] in
lemma cutoff {b : A → X → ℝ} (hp : 0 ≤ M) (hy : MeasurableSet Y)
    (hv : ∀ i ∈ S, ∀ x : X, v i • x ∈ Y ↔ x ∈ Y)
    (hm : ∀ i, Measurable (b i)) (hb : ∀ i x, b i x ∈ Icc 0 M)
    (hd : ∀ x ∈ C, 1 < ∑ i ∈ S, (b i x - b i (v i • x))) :
    ∃ f : A → X → ℝ, (∀ i, Measurable (f i)) ∧ (∀ i x, f i x ∈ Icc 0 M) ∧
    ∀ x, Y.indicator (1 : X → ℝ) x -
      (1 + S.card * M) * (Y \ C).indicator (1 : X → ℝ) x ≤
        ∑ i ∈ S, (f i x - f i (v i • x)) := by
  let f (i : A) := Y.indicator (b i)
  have bf (i : A) (x : X) : f i x ∈ Icc 0 M := by
    by_cases hx : x ∈ Y
    · simp only [f, indicator_of_mem hx]
      exact hb i x
    simpa only [f, indicator_of_notMem hx] using (show (0:ℝ) ∈ Icc 0 M from ⟨le_rfl, hp⟩)
  refine ⟨f, fun i => (hm i).indicator hy, bf, ?_⟩
  intro x
  by_cases hx : x ∈ Y
  · rw [indicator_of_mem hx, Pi.one_apply]
    by_cases h : x ∈ C
    · rw [indicator_of_notMem (show x ∉ Y \ C from fun he => he.2 h), mul_zero, sub_zero]
      refine (hd x h).le.trans (le_of_eq (Finset.sum_congr rfl ?_))
      intro i hi
      rw [show f i x = b i x from indicator_of_mem hx _,
        show f i (v i • x) = b i (v i • x) from indicator_of_mem ((hv i hi x).mpr hx) _]
    rw [indicator_of_mem (show x ∈ Y \ C from ⟨hx,h⟩), Pi.one_apply]
    calc
      _ = ∑ _i ∈ S, -M := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum fun i _ => by
        linarith only [(bf i x).1, (bf i (v i • x)).2]
  rw [indicator_of_notMem hx, indicator_of_notMem (show x ∉ Y \ C from fun he => hx he.1),
    mul_zero, sub_zero]
  apply Finset.sum_nonneg
  intro i hi
  simp only [f, indicator_of_notMem hx, indicator_of_notMem (mt (hv i hi x).mp hx),
    sub_self, le_refl]


lemma field_forces_gap [MetricSpace X] [BorelSpace X] [SecondCountableTopology X]
    [ProperSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (hp : 0 ≤ M) (hy : MeasurableSet Y) (hmass : 1/2 ≤ μ.real Y)
    (hv : ∀ i ∈ S, ∀ x : X, v i • x ∈ Y ↔ x ∈ Y)
    (hfield : ∀ C ⊆ Y, IsCompact C →
      ∃ b : A → X → ℝ, (∀ i, Measurable (b i)) ∧ (∀ i x, b i x ∈ Icc 0 M) ∧
        ∀ x ∈ C, 1 < ∑ i ∈ S, (b i x - b i (v i • x))) :
    ∃ i ∈ S, Bound S M ≤
      (μ.toSignedMeasure - (μ.map (v i • ·)).toSignedMeasure).totalVariation.real univ := by
  have hpos := bound_pos S hp
  obtain ⟨C, hc, kc, hsize⟩ := hy.exists_isCompact_sdiff_lt
    (measure_ne_top μ Y) (ENNReal.ofReal_pos.mpr hpos).ne'
  have hsmall : μ.real (Y \ C) < Bound S M := by
    rw [← ENNReal.toReal_ofReal hpos.le, measureReal_def]
    exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hsize
  have hdiff : MeasurableSet (Y \ C) := hy.diff kc.measurableSet
  obtain ⟨b, mb, bb, db⟩ := hfield C hc kc
  obtain ⟨f, mf, bf, df⟩ := cutoff hp hy hv mb bb db
  let L := 1 + (S.card : ℝ) * M
  let F (i : A) (x : X) := f i x - f i (v i • x)
  have hf (i : A) := bounded_integrable μ (mf i) (bf i)
  have hg (i : A) : Integrable (fun x => f i (v i • x)) μ :=
    (bounded_integrable (μ.map (v i • ·)) (mf i) (bf i)).comp_measurable
      (measurable_const_smul _)
  have hF (i : A) (_ : i ∈ S) : Integrable (F i) μ := (hf i).sub (hg i)
  have hl : μ.real Y - L * μ.real (Y \ C) ≤ ∑ i ∈ S, ∫ x, F i x ∂μ := by
    have ih : Integrable (Y.indicator (1 : X → ℝ)) μ := (integrable_const _).indicator hy
    have il : Integrable (fun x => L * (Y \ C).indicator (1 : X → ℝ) x) μ :=
      ((integrable_const _).indicator hdiff).const_mul L
    rw [← integral_indicator_one hy, ← integral_indicator_one hdiff, ← integral_const_mul,
      ← integral_sub ih il, ← integral_finsetSum S hF]
    exact integral_mono (ih.sub il) (integrable_finsetSum _ hF) df
  by_contra! hbad
  have hu : ∑ i ∈ S, ∫ x, F i x ∂μ ≤ (S.card : ℝ) * (M * Bound S M) := by
    rw [← nsmul_eq_mul]
    apply Finset.sum_le_card_nsmul
    intro i hi
    unfold F
    rw [integral_sub (hf i) (hg i), ← integral_map
      (measurable_const_smul (v i)).aemeasurable (mf i).aestronglyMeasurable]
    exact (integral_sub_le_tv _ _ (mf i) (bf i) hp).trans
      (mul_le_mul_of_nonneg_left (hbad i hi).le hp)
  have hL : 0 < L := by unfold L; positivity
  have hval : L * Bound S M = 1/4 := mul_div_cancel₀ _ hL.ne'
  have hrem := mul_lt_mul_of_pos_left hsmall hL
  unfold L at hl hval hrem
  linarith only [hmass, hl, hu, hval, hrem, hpos]

end Cut
end BorelEquidecomposition.ProductGap
