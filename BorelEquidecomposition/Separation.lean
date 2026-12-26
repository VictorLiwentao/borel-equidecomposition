module

public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-!
# Continuous divergence witnesses on compact sets

Section 3. The separation argument uses all fields valued in a fixed box.
A single nonzero coordinate already suffices to contradict the separating
probability, so a bound on the sum of all the field norms is unnecessary.
-/

@[expose] public section

open Set MeasureTheory
open scoped ENNReal CompactlySupported

namespace BorelEquidecomposition
namespace Separation

variable {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
  [MeasurableSpace Z] [BorelSpace Z]

/-- Normalizing the functional before applying Riesz–Markov yields a probability. -/
private theorem represent (L : StrongDual ℝ C(Z, ℝ)) (hmono : Monotone L)
    (h1 : 0 < L 1) :
    ∃ μ : Measure Z, IsProbabilityMeasure μ ∧ ∀ f : C(Z, ℝ),
      (∫ x, f x ∂μ) = L f / L 1 := by
  let Λ : C_c(Z, ℝ) →ₚ[ℝ] ℝ :=
    { toFun f := L f.toContinuousMap / L 1
      map_add' f g := by
        change L (f.toContinuousMap + g.toContinuousMap) / L 1 = _
        rw [map_add, add_div]
      map_smul' a f := by
        change L (a • f.toContinuousMap) / L 1 = a * (L f.toContinuousMap / L 1)
        rw [map_smul, smul_eq_mul, mul_div_assoc]
      monotone' f g h := div_le_div_of_nonneg_right (hmono (show f.toContinuousMap ≤
        g.toContinuousMap from h)) h1.le }
  let μ := RealRMK.rieszMeasure Λ
  have hr (f : C(Z, ℝ)) : (∫ x, f x ∂μ) = L f / L 1 := by
    let f' : C_c(Z, ℝ) :=
      { toContinuousMap := f, hasCompactSupport' := HasCompactSupport.of_compactSpace _ }
    exact RealRMK.integral_rieszMeasure Λ f'
  refine ⟨μ, ⟨?_⟩, hr⟩
  have hc := hr 1
  change (∫ _ : Z, (1 : ℝ) ∂μ) = L 1 / L 1 at hc
  rw [integral_const, smul_eq_mul, mul_one, div_self h1.ne'] at hc
  exact (ENNReal.toReal_eq_one_iff _).mp hc

/-- If a convex set of functions containing zero never lies strictly
above one pointwise, one probability bounds every function in the set. -/
theorem separating_probability (T : Set C(Z, ℝ)) (hT : Convex ℝ T) (h0 : 0 ∈ T)
    (hno : ∀ f ∈ T, ¬ (∀ x, 1 < f x)) :
    ∃ μ : Measure Z, IsProbabilityMeasure μ ∧ ∀ f ∈ T, (∫ x, f x ∂μ) ≤ 1 := by
  let U := {f : C(Z, ℝ) | ∀ x, 1 < f x}
  have ho : IsOpen U := by
    simpa [U, MapsTo] using (ContinuousMap.isOpen_setOfPred_mapsTo
      (isCompact_univ (X := Z)) (isOpen_Ioi (a := (1 : ℝ))))
  have hv : Convex ℝ U := by
    intro f hf g hg a b ha hb hab x
    change 1 < a * f x + b * g x
    exact (convex_Ioi (1 : ℝ) (hf x) (hg x) ha hb hab)
  have hd : Disjoint U T := Set.disjoint_left.mpr fun f hf ht => hno f ht hf
  obtain ⟨F, t, hU, ht⟩ := geometric_hahn_banach_open hv ho hT hd
  let L := -F
  have hu (f : C(Z, ℝ)) (hf : ∀ x, 1 < f x) : -t < L f := neg_lt_neg (hU f hf)
  have hlo (f : C(Z, ℝ)) (hf : f ∈ T) : L f ≤ -t := neg_le_neg (ht f hf)
  have ht0 := hlo _ h0
  rw [map_zero] at ht0
  have h2 := hu ((2 : ℝ) • (1 : C(Z, ℝ))) (fun x => by
    change 1 < (2 : ℝ) * 1
    norm_num)
  rw [map_smul, smul_eq_mul] at h2
  have h1 : 0 < L 1 := by linarith
  have hmono : Monotone L := by
    intro f g hfg
    by_contra! h
    let a := (2 * L 1) / (L f - L g)
    have ha : 0 < a := div_pos (by positivity) (sub_pos.mpr h)
    have hh := hu ((2 : ℝ) • (1 : C(Z, ℝ)) + a • (g - f)) (fun x => by
      change 1 < 2 * (1 : ℝ) + a * (g x - f x)
      have hx : 0 ≤ a * (g x - f x) := mul_nonneg ha.le (sub_nonneg.mpr (hfg x))
      linarith only [hx])
    rw [map_add, map_smul, map_smul, map_sub, smul_eq_mul, smul_eq_mul] at hh
    have he : a * (L f - L g) = 2 * L 1 := div_mul_cancel₀ _ (sub_pos.mpr h).ne'
    linarith
  have hb : -t ≤ L 1 := by
    by_contra! h
    let d := -t / L 1
    have hd : 1 < d := (one_lt_div h1).mpr h
    have hh := hu (d • (1 : C(Z, ℝ))) (fun x => by
      change 1 < d * (1 : ℝ)
      rwa [mul_one])
    rw [map_smul, smul_eq_mul, show d * L 1 = -t from div_mul_cancel₀ _ h1.ne'] at hh
    exact lt_irrefl _ hh
  obtain ⟨μ, hμ, hr⟩ := represent L hmono h1
  refine ⟨μ, hμ, ?_⟩
  intro f hf
  rw [hr, div_le_one h1]
  exact (hlo f hf).trans hb

section Fields

variable {G X : Type*} [Group G] [MulAction G X] [MetricSpace X]

/-- Restrictions to the compact set of divergences of continuous fields
on the ambient space, with componentwise bounds. -/
def divergences (S : Finset G) (E : Set X) (M : ℝ) : Set C(E, ℝ) :=
  {f | ∃ b : G → X → ℝ, (∀ g, Continuous (b g)) ∧
    (∀ g x, b g x ∈ Icc 0 M) ∧
    ∀ x : E, f x = ∑ g ∈ S, (b g x - b g (g⁻¹ • (x : X)))}

theorem convex_divergences (S : Finset G) (E : Set X) (M : ℝ) :
    Convex ℝ (divergences S E M) := by
  rintro f ⟨c, hc, hbc, hfc⟩ g ⟨d, hd, hbd, hgd⟩ a b ha hb hab
  refine ⟨fun i x => a * c i x + b * d i x, ?_, ?_, ?_⟩
  · intro i
    exact (continuous_const.mul (hc i)).add (continuous_const.mul (hd i))
  · intro i x
    exact (convex_Icc (0 : ℝ) M (hbc i x) (hbd i x) ha hb hab)
  · intro x
    change a * f x + b * g x = _
    rw [hfc, hgd, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)

theorem zero_mem_divergences (S : Finset G) (E : Set X) {M : ℝ} (hm : 0 ≤ M) :
    0 ∈ divergences S E M := by
  refine ⟨fun _ _ => 0, fun _ => continuous_const, fun _ _ => ⟨le_rfl, hm⟩, ?_⟩
  intro x
  simp

variable [ContinuousConstSMul G X]

/-- An individual test function on the ambient space gives a divergence
with just one active edge label. Shifting by a constant makes the field
nonnegative without changing its divergence. -/
theorem test_divergence {S : Finset G} (E : Set X) {η : ℝ} (hη : 0 < η)
    {g : G} (hg : g ∈ S) {f : X → ℝ} (hf : Continuous f) (hb : ∀ x, |f x| ≤ 1) :
    ∃ d ∈ divergences S E (4 / η), ∀ x : E,
      d x = (2 / η) * (f x - f (g⁻¹ • (x : X))) := by
  classical
  let b (i : G) (x : X) := if i = g then (2 / η) * (1 + f x) else 0
  have c : Continuous (fun x : E => (2 / η) * (f x - f (g⁻¹ • (x : X)))) :=
    continuous_const.mul ((hf.comp continuous_subtype_val).sub
      (hf.comp ((continuous_const_smul g⁻¹).comp continuous_subtype_val)))
  refine ⟨⟨_, c⟩, ⟨b, ?_, ?_, ?_⟩, fun x => rfl⟩
  · intro i
    by_cases h : i = g
    · simp only [b, h, ite_true]
      exact continuous_const.mul (continuous_const.add hf)
    · simpa [b, h] using (continuous_const (X := X) (y := (0 : ℝ)))
  · intro i x
    have hu : 0 < 2 / η := by positivity
    by_cases h : i = g
    · simp only [b, h, ite_true, mem_Icc]
      obtain ⟨hlo, hhi⟩ := abs_le.mp (hb x)
      refine ⟨mul_nonneg hu.le (by linarith), ?_⟩
      calc
        _ ≤ (2 / η) * 2 := (mul_le_mul_of_nonneg_left (by linarith) hu.le)
        _ = 4 / η := by ring
    · simp only [b, h, ite_false, mem_Icc]
      exact ⟨le_rfl, by positivity⟩
  · intro x
    rw [Finset.sum_eq_single_of_mem g hg]
    · change (2 / η) * (f x - f (g⁻¹ • (x : X))) = _
      simp only [b, ite_true]
      ring
    · intro i _ hi
      simp [b, hi]

end Fields
end Separation

open Separation

/-- Continuous-test form of displacement on the compact set.  The strict
threshold η/2 leaves room to approximate a supremum bounded below by η. -/
def TestGap {G X : Type*} [Group G] [MulAction G X] [MetricSpace X]
    [MeasurableSpace X] (S : Finset G) (E : Set X) (η : ℝ) : Prop :=
  ∀ μ : Measure E, IsProbabilityMeasure μ → ∃ g ∈ S, ∃ f : X → ℝ,
    Continuous f ∧ (∀ x, |f x| ≤ 1) ∧
    η / 2 < |∫ x : E, (f x - f (g⁻¹ • (x : X))) ∂μ|

/-- Compact-set separation in the local divergence lemma. This includes
empty compact sets, for which the conclusion holds with the zero field. -/
theorem continuous_field_of_gap {G X : Type*} [Group G] [MulAction G X]
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [ContinuousConstSMul G X]
    {S : Finset G} {E : Set X} {η : ℝ} (hη : 0 < η) (hE : IsCompact E)
    (hgap : TestGap S E η) :
    ∃ b : G → X → ℝ, (∀ g, Continuous (b g)) ∧
      (∀ g x, b g x ∈ Icc 0 (4 / η)) ∧
      ∀ x ∈ E, 1 < ∑ g ∈ S, (b g x - b g (g⁻¹ • x)) := by
  have : CompactSpace E := isCompact_iff_compactSpace.mp hE
  let T := divergences S E (4 / η)
  by_contra hn
  have hno : ∀ d ∈ T, ¬ (∀ x, 1 < d x) := by
    rintro d ⟨b, hb, hbounds, hd⟩ hd'
    refine hn ⟨b, hb, hbounds, ?_⟩
    intro x hx
    have h := hd' ⟨x, hx⟩
    rw [hd] at h
    exact h
  obtain ⟨μ, hμ, hbound⟩ := separating_probability T (convex_divergences _ _ _)
    (zero_mem_divergences _ _ (by positivity)) hno
  obtain ⟨g, hg, f, hf, hb, ht⟩ := hgap μ hμ
  have htest (a : X → ℝ) (ha : Continuous a) (ha' : ∀ x, |a x| ≤ 1) :
      (∫ x : E, (a x - a (g⁻¹ • (x : X))) ∂μ) ≤ η / 2 := by
    obtain ⟨d, hd, heq⟩ := test_divergence E hη hg ha ha'
    have h := hbound d hd
    simp_rw [heq] at h
    rw [integral_const_mul, div_mul_eq_mul_div, div_le_iff₀ hη] at h
    linarith
  have hhi := htest f hf hb
  have hlo := htest (fun x => -f x) hf.neg (by intro x; simpa using hb x)
  simp_rw [show ∀ x y, -f x - -f y = -(f x - f y) from fun x y => by ring] at hlo
  rw [integral_neg] at hlo
  exact ht.not_ge (abs_le.mpr ⟨by linarith, hhi⟩)

/-- Singular displacement using the Jordan decomposition of the signed
difference. Mutually singular probability measures are at distance two. -/
def TvGap {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
    (S : Finset G) (K : Set X) (m : Measure X) (η : ℝ) : Prop :=
  ∀ (ν : Measure X) [IsProbabilityMeasure ν], ν ⟂ₘ m → ν Kᶜ = 0 →
    ∃ g ∈ S, η ≤ (ν.toSignedMeasure - (ν.map (g • ·)).toSignedMeasure).totalVariation.real univ

namespace Separation

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

omit [MetricSpace X] [BorelSpace X] in
/-- For probabilities the total variation norm is twice the discrepancy
of a positive Hahn set. -/
theorem tv_witness (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∃ A : Set X, MeasurableSet A ∧
      (μ.toSignedMeasure - ν.toSignedMeasure).totalVariation.real univ =
        2 * (μ.real A - ν.real A) := by
  let D := μ.toSignedMeasure - ν.toSignedMeasure
  let J := D.toJordanDecomposition
  obtain ⟨N, hn, hp, hq⟩ := J.mutuallySingular
  refine ⟨Nᶜ, hn.compl, ?_⟩
  have hd (A : Set X) (hA : MeasurableSet A) :
      μ.real A - ν.real A = J.posPart.real A - J.negPart.real A :=
    (Measure.toSignedMeasure_sub_apply hA).symm.trans (D.apply_eq_posPart_real_sub_negPart_real hA)
  have hu := hd univ MeasurableSet.univ
  simp only [probReal_univ, sub_self] at hu
  have hpos : J.posPart.real N = 0 := by simp [Measure.real, hp]
  have hneg : J.negPart.real Nᶜ = 0 := by simp [Measure.real, hq]
  have hsum := measureReal_add_measureReal_compl (μ := J.posPart) hn
  change (J.posPart + J.negPart).real univ = _
  rw [measureReal_add_apply, hd _ hn.compl]
  linarith

private lemma bounded_integrable (μ : Measure X) [IsFiniteMeasure μ] {f : X → ℝ}
    (hc : Continuous f) (hb : ∀ x, f x ∈ Icc 0 1) : Integrable f μ := by
  apply Integrable.of_bound hc.aestronglyMeasurable 1
  exact Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hb x).1]
    exact (hb x).2

/-- Regularize the Hahn set for the two measures separately. -/
theorem continuous_test (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {η : ℝ} (hη : 0 < η)
    (h : η ≤ (μ.toSignedMeasure - ν.toSignedMeasure).totalVariation.real univ) :
    ∃ f : X → ℝ, Continuous f ∧ (∀ x, |f x| ≤ 1) ∧
      η / 2 < (∫ x, f x ∂μ) - ∫ x, f x ∂ν := by
  obtain ⟨A, hA, hgap⟩ := tv_witness μ ν
  let ε := ENNReal.ofReal (η / 8)
  have hε : ε ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity : 0 < η / 8)).ne'
  have hε' : ε ≠ ∞ := ENNReal.ofReal_ne_top
  have er : ε.toReal = η / 8 := ENNReal.toReal_ofReal (by positivity)
  obtain ⟨K, hka, hk, hμ⟩ := hA.exists_isClosed_lt_add (measure_ne_top μ A) hε
  obtain ⟨U, hau, hu, hν⟩ := A.exists_isOpen_lt_add (measure_ne_top ν A) hε
  have hμ' : μ.real A < μ.real K + η / 8 := by
    have ht := (ENNReal.toReal_lt_toReal (measure_ne_top μ A)
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ K, hε'⟩)).mpr hμ
    rwa [ENNReal.toReal_add (measure_ne_top μ K) hε', er] at ht
  have hν' : ν.real U < ν.real A + η / 8 := by
    have ht := (ENNReal.toReal_lt_toReal (measure_ne_top ν U)
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top ν A, hε'⟩)).mpr hν
    rwa [ENNReal.toReal_add (measure_ne_top ν A) hε', er] at ht
  obtain ⟨u, hu0, hu1, hb⟩ := exists_continuous_zero_one_of_isClosed hu.isClosed_compl hk
    (Set.disjoint_left.mpr fun x hxc hx => hxc (hau (hka hx)))
  have hlow : μ.real K ≤ ∫ x, u x ∂μ := by
    rw [← integral_indicator_one hk.measurableSet]
    refine integral_mono ((integrable_const (1 : ℝ)).indicator hk.measurableSet)
      (bounded_integrable μ u.continuous hb) ?_
    intro x
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx]
      exact (hu1 hx).symm.le
    · rw [Set.indicator_of_notMem hx]
      exact (hb x).1
  have hhigh : (∫ x, u x ∂ν) ≤ ν.real U := by
    rw [← integral_indicator_one hu.measurableSet]
    refine integral_mono (bounded_integrable ν u.continuous hb)
      ((integrable_const (1 : ℝ)).indicator hu.measurableSet) ?_
    intro x
    by_cases hx : x ∈ U
    · rw [Set.indicator_of_mem hx]
      exact (hb x).2
    · rw [Set.indicator_of_notMem hx]
      exact (hu0 hx).le
  refine ⟨fun x => 2 * u x - 1, (continuous_const.mul u.continuous).sub
      continuous_const, fun x => abs_le.mpr ?_, ?_⟩
  · constructor <;> linarith [(hb x).1, (hb x).2]
  · have hi (ρ : Measure X) [IsProbabilityMeasure ρ] :
        (∫ x, 2 * u x - 1 ∂ρ) = 2 * (∫ x, u x ∂ρ) - 1 := by
      rw [integral_sub ((bounded_integrable ρ u.continuous hb).const_mul _)
        (integrable_const _), integral_const_mul]
      simp
    rw [hi, hi]
    linarith

end Separation

/-- A probability on a compact null set pushes forward to a singular
probability on the ambient space. Symmetry changes the pushforward
label into the inverse label in the incoming term. -/
theorem TvGap.testGap {G X : Type*} [Group G] [MulAction G X]
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [ContinuousConstSMul G X]
    {S : Finset G} {K E : Set X} {m : Measure X} {η : ℝ}
    (h : TvGap S K m η) (hη : 0 < η) (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hes : E ⊆ K) (he : IsCompact E) (hn : m E = 0) : TestGap S E η := by
  intro μ hμ
  let i : E → X := Subtype.val
  have hi : Measurable i := measurable_subtype_coe
  let ν := μ.map i
  have he0 : ν Eᶜ = 0 := by
    change μ.map i Eᶜ = 0
    rw [Measure.map_apply hi he.isClosed.measurableSet.compl]
    have hu : i ⁻¹' Eᶜ = ∅ := by ext x; simp [i]
    simp [hu]
  have hsing : ν ⟂ₘ m :=
    ⟨Eᶜ, he.isClosed.measurableSet.compl, he0, by simpa using hn⟩
  obtain ⟨g, hg, htv⟩ := h ν hsing (measure_mono_null (compl_subset_compl.mpr hes) he0)
  obtain ⟨f, hf, hb, htest⟩ := continuous_test ν (ν.map (g • ·)) hη htv
  refine ⟨g⁻¹, hs _ hg, f, hf, hb, ?_⟩
  simp only [inv_inv]
  have hg' : Measurable (fun x : X => g • x) := (continuous_const_smul g).measurable
  rw [integral_map hg'.aemeasurable hf.aestronglyMeasurable] at htest
  have hmeas : Measurable (fun x : X => f (g • x)) := hf.measurable.comp hg'
  unfold ν at htest
  rw [integral_map hi.aemeasurable hf.aestronglyMeasurable,
      integral_map hi.aemeasurable hmeas.aestronglyMeasurable] at htest
  have hint (p : E → X) (hp : Measurable p) : Integrable (fun x => f (p x)) μ :=
    Integrable.of_bound (hf.measurable.comp hp).aestronglyMeasurable 1
      (Filter.Eventually.of_forall (fun x => by
        change ‖f (p x)‖ ≤ 1
        rw [Real.norm_eq_abs]
        exact hb _))
  rw [integral_sub (hint (fun z => (z : X)) hi) (hint (fun z => g • (z : X)) (hg'.comp hi))]
  exact htest.trans_le (le_abs_self _)

end BorelEquidecomposition
