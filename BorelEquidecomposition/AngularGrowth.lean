module

public import BorelEquidecomposition.Expansion
public import BorelEquidecomposition.ThresholdCentres

/-!
# From angular control and radial mixing to expansion

Normalize the restriction of the ambient measure to a prospective test
set. Its angular displacement is controlled by the new mass reached by a
finite family of motions. For the intervening translation only the portion
that lands inside the domain matters, since the final angular average
cannot bring an exterior point back inside.
-/

@[expose] public section

open Set MeasureTheory
open scoped ENNReal Pointwise

namespace BorelEquidecomposition

open Centres

variable {X : Type*} [MeasurableSpace X] {m : Measure X} {P E : Set X}

private lemma reverse_event_le (μ ν : ProbabilityMeasure X) {F : Set X}
    (hF : MeasurableSet F) :
    2 * ((ν : Measure X).real F - (μ : Measure X).real F) ≤ tv μ ν := by
  have h := event_le μ ν hF.compl
  rw [measureReal_compl hF, measureReal_compl hF, probReal_univ, probReal_univ] at h
  linarith

private lemma tv_map_le (μ ν : ProbabilityMeasure X) {f : X → X} (hf : Measurable f) :
    tv (μ.map f) (ν.map f) ≤ tv μ ν := by
  obtain ⟨D, hD, h⟩ := tv_event (μ.map f) (ν.map f)
  rw [h, measureReal_def, measureReal_def, ProbabilityMeasure.toMeasure_map,
    ProbabilityMeasure.toMeasure_map, Measure.map_apply hf hD, Measure.map_apply hf hD]
  exact event_le μ ν (hf hD)

private lemma normalized_on (hp : MeasurableSet P) (hfin : m P ≠ ∞) (he : E ⊆ P)
    (hpos : 0 < m.real E) :
    ∃ ν : ProbabilityMeasure X, (ν : Measure X) Pᶜ = 0 ∧
      ∀ D, MeasurableSet D → (ν : Measure X).real D * m.real E = m.real (D ∩ E) := by
  have hefin := measure_ne_top_of_subset he hfin
  have hne : m E ≠ 0 := by
    intro h
    rw [measureReal_def, h, ENNReal.toReal_zero] at hpos
    exact lt_irrefl _ hpos
  let ν : ProbabilityMeasure X := ⟨(m E)⁻¹ • m.restrict E, ⟨by
    rw [Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter,
      smul_eq_mul, ENNReal.inv_mul_cancel hne hefin]⟩⟩
  refine ⟨ν, ?_, ?_⟩
  · change ((m E)⁻¹ • m.restrict E) Pᶜ = 0
    have : Pᶜ ∩ E = ∅ := eq_empty_of_forall_notMem (fun _ h ↦ h.1 (he h.2))
    rw [Measure.smul_apply, Measure.restrict_apply hp.compl, this, measure_empty, smul_zero]
  · intro D hD
    change (((m E)⁻¹ • m.restrict E) D).toReal * (m E).toReal = _
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hD,
      ENNReal.toReal_mul, ENNReal.toReal_inv, mul_comm, ← mul_assoc,
      mul_inv_cancel₀ (show (m E).toReal ≠ 0 from hpos.ne'), one_mul]
    rfl

variable {G : Type*} [Group G] [MulAction G X] [MeasurableConstSMul G X]
    [SMulInvariantMeasure G X m]

/-- A normalized translate can gain on a given event only through new points
of the translated set that lie in that event. -/
private lemma shift_event_le {ν : ProbabilityMeasure X} (hpos : 0 < m.real E)
    (hn : ∀ D, MeasurableSet D → (ν : Measure X).real D * m.real E = m.real (D ∩ E))
    (hefin : m E ≠ ∞) {Z : Set X} (hzfin : m Z ≠ ∞)
    (g : G) {D : Set X} (hD : MeasurableSet D)
    (hs : D ∩ g • E ⊆ (D ∩ E) ∪ Z) :
    (ν.map (g • ·) : Measure X).real D ≤ (ν : Measure X).real D + m.real Z / m.real E := by
  have hm := measurable_const_smul (α := X) g
  have hu := measure_union_lt_top
    (lt_top_iff_ne_top.mpr (measure_ne_top_of_subset
      (show D ∩ E ⊆ E from inter_subset_right) hefin)) (lt_top_iff_ne_top.mpr hzfin)
  have hsub : g • (((g • ·) ⁻¹' D) ∩ E) ⊆ (D ∩ E) ∪ Z := by
    rintro _ ⟨x, ⟨hx, hxe⟩, rfl⟩
    exact hs ⟨hx, x, hxe, rfl⟩
  have hle := (measureReal_mono hsub hu.ne).trans (measureReal_union_le _ _)
  rw [measureReal_def, measure_smul, ← measureReal_def] at hle
  rw [← sub_le_iff_le_add', le_div_iff₀ hpos, sub_mul, hn D hD,
    measureReal_def, ProbabilityMeasure.toMeasure_map, Measure.map_apply hm hD,
    ← measureReal_def, hn _ (hm hD)]
  exact sub_le_iff_le_add'.mpr hle

variable {Ω : Type*} [MeasurableSpace Ω] {σ : ProbabilityMeasure Ω}
    {A : Ω × X → X} {Q : Finset G} {κ : ℝ}

omit [MeasurableConstSMul G X] in
/-- For a rotation, bound TV by testing the complementary event to the
one witnessing the distance. -/
private lemma angular_cost (control : OneCentre (avg σ A) Q κ)
    (ν : ProbabilityMeasure X) (d : ℝ)
    (hs : ∀ g ∈ Q, ∀ D, MeasurableSet D →
      (ν.map (g • ·) : Measure X).real D ≤ (ν : Measure X).real D + d) :
    tv ν (avg σ A ν) ≤ (2 / κ^2 * Q.card * 2) * d := by
  refine (control ν).trans ?_
  have hsum : ∑ g ∈ Q, tv ν (ν.map (g • ·)) ≤ ∑ _g ∈ Q, 2 * d := by
    refine Finset.sum_le_sum ?_
    intro g hg
    obtain ⟨D, hD, h⟩ := tv_event ν (ν.map (g • ·))
    have h' := hs g hg Dᶜ hD.compl
    rw [measureReal_compl hD, measureReal_compl hD, probReal_univ, probReal_univ] at h'
    linarith
  refine (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 2 / κ^2)).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  ring

omit [MeasurableConstSMul G X] in
/-- After the translation we use the local cost only for subsets of the
domain. This is where invariance of the domain under the random maps
enters the proof. -/
private lemma localized_cost (hA : Measurable A)
    (hpres : ∀ ω x, A (ω,x) ∈ P ↔ x ∈ P) (ν : ProbabilityMeasure X) (t : G) (d : ℝ)
    (hs : ∀ D ⊆ P, MeasurableSet D →
      (ν.map (t • ·) : Measure X).real D ≤ (ν : Measure X).real D + d)
    {F : Set X} (hf : F ⊆ P) (hF : MeasurableSet F) :
    (avg σ A (ν.map (t • ·)) : Measure X).real F ≤ (avg σ A ν : Measure X).real F + d := by
  obtain ⟨hi, ei⟩ := event_avg σ A hA (ν.map (t • ·)) hF
  obtain ⟨hj, ej⟩ := event_avg σ A hA ν hF
  rw [ei, ej]
  have hconst : Integrable (fun _ : Ω => d) (σ : Measure Ω) := integrable_const _
  refine (integral_mono hi (hj.add hconst) ?_).trans_eq ?_
  · intro ω
    exact hs _ (fun x hx ↦ (hpres ω x).mp (hf hx))
      ((hA.comp (measurable_prodMk_left (x := ω))) hF)
  · simp only [Pi.add_apply]
    rw [integral_add hj hconst, integral_const, probReal_univ, one_smul]

/-- The two uses of angular displacement each cost at most half the
total variation. The intervening translation is charged separately. -/
private lemma transfer_cost (hA : Measurable A)
    (hpres : ∀ ω x, A (ω,x) ∈ P ↔ x ∈ P) (ν : ProbabilityMeasure X) (t : G) (d : ℝ)
    (hs : ∀ D ⊆ P, MeasurableSet D →
      (ν.map (t • ·) : Measure X).real D ≤ (ν : Measure X).real D + d)
    {F : Set X} (hf : F ⊆ P) (hF : MeasurableSet F) (hz : (ν : Measure X).real F = 0) :
    (avg σ A ((avg σ A ν).map (t • ·)) : Measure X).real F ≤ tv ν (avg σ A ν) + d := by
  have h₁ := reverse_event_le ν (avg σ A ν) hF
  have h₂ := localized_cost (σ := σ) hA hpres ν t d hs hf hF
  have h₃ := (reverse_event_le (avg σ A (ν.map (t • ·)))
    (avg σ A ((avg σ A ν).map (t • ·))) hF).trans
    ((avg_contract σ A hA _ _).trans (tv_map_le _ _ (measurable_const_smul t)))
  linarith


/-- A lower mass bound for two angular averages with one fixed motion
between them and a one-centre TV estimate imply the full domain of
expansion property. The one-step family consists of the rotations in
the estimate, the intervening motion, and the identity. -/
theorem DomainExpansion.of_angular
    (hA : Measurable A) (hp : MeasurableSet P) (hfin : m P ≠ ∞) (hpos : 0 < m.real P)
    (hpres : ∀ ω x, A (ω,x) ∈ P ↔ x ∈ P)
    (hq : ∀ g ∈ Q, ∀ x ∈ P, g • x ∈ P)
    (hk : 0 < κ) (control : Centres.OneCentre (Centres.avg σ A) Q κ) (t : G)
    (mixing : ∃ c : ℝ, 0 < c ∧ ∀ ν : ProbabilityMeasure X, (ν : Measure X) Pᶜ = 0 →
      ∀ F ⊆ P, MeasurableSet F → c * m.real F ≤
      (Centres.avg σ A ((Centres.avg σ A ν).map (t • ·)) : Measure X).real F) :
    DomainExpansion G m P := by
  classical
  obtain ⟨c, hc, mix⟩ := mixing
  let C : ℝ := 2 / κ^2 * Q.card * 2 + 1
  have hC : 0 < C := by unfold C; positivity
  let W := insert (1 : G) (insert t Q)
  refine DomainExpansion.of_growth (S := W) hp hfin hpos (div_pos hc hC) ?_
  intro E he hE
  let L := P ∩ motions W E
  have hL : E ⊆ L := fun x hx ↦
    ⟨he hx, 1, Finset.mem_insert_self .., x, hx, one_smul _ _⟩
  have hLfin : m L ≠ ∞ := measure_ne_top_of_subset inter_subset_left hfin
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := m) (s := E)) with hz | hEpos
  · rw [← hz, mul_zero, zero_mul, add_zero]
    exact measureReal_nonneg
  let Z := L \ E
  have hzfin : m Z ≠ ∞ := measure_ne_top_of_subset sdiff_subset hLfin
  have hefin := measure_ne_top_of_subset he hfin
  obtain ⟨ν, hν, hn⟩ := normalized_on hp hfin he hEpos
  let d := m.real Z / m.real E
  have hqcost : tv ν (avg σ A ν) ≤ (2 / κ^2 * Q.card * 2) * d := by
    apply angular_cost control
    intro g hg D hD
    apply shift_event_le hEpos hn hefin hzfin g hD
    rintro _ ⟨hx, y, hy, rfl⟩
    by_cases hgy : g • y ∈ E
    · exact Or.inl ⟨hx, hgy⟩
    exact Or.inr ⟨⟨hq g hg y (he hy), g, by simp [W, hg], y, hy, rfl⟩, hgy⟩
  have ht : ∀ D ⊆ P, MeasurableSet D →
      (ν.map (t • ·) : Measure X).real D ≤ (ν : Measure X).real D + d := by
    intro D hd hD
    apply shift_event_le hEpos hn hefin hzfin t hD
    rintro _ ⟨hx, y, hy, rfl⟩
    by_cases hty : t • y ∈ E
    · exact Or.inl ⟨hx, hty⟩
    exact Or.inr ⟨⟨hd hx, t, by simp [W], y, hy, rfl⟩, hty⟩
  have hF := hp.diff hE
  have hzero : (ν : Measure X).real (P \ E) = 0 := by
    have h := hn _ hF
    rw [sdiff_inter_self, measureReal_empty] at h
    exact (mul_eq_zero.mp h).resolve_right hEpos.ne'
  have upper := transfer_cost (σ := σ) hA hpres ν t d ht sdiff_subset hF hzero
  have lower := mix ν hν (P \ E) sdiff_subset hF
  have hbound : c * (m.real P - m.real E) ≤ C * (m.real Z / m.real E) := by
    rw [← measureReal_sdiff he hE hfin]
    unfold C
    rw [add_mul, one_mul]
    exact (lower.trans upper).trans (add_le_add_left hqcost _)
  rw [← mul_div_assoc, le_div_iff₀ hEpos] at hbound
  have hstep : c / C * m.real E * (m.real P - m.real E) ≤ m.real Z := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hC]
    rw [mul_comm (m.real Z), mul_right_comm c]
    exact hbound
  change _ ≤ m.real L
  rw [show m.real Z = m.real L - m.real E from measureReal_sdiff hL hE hLfin] at hstep
  exact (add_le_of_le_sub_left hstep)

end BorelEquidecomposition
