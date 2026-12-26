module

public import BorelEquidecomposition.Euclidean
public import BorelEquidecomposition.Expansion
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Fiber expansion and rounding

A fixed finite set of motions expands every small set. Applying the same
estimate to the part missed by its inverse motions also controls the
complement of a large set. This pays for rounding a fiber to either the
empty set or the full domain.
-/
@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped ENNReal symmDiff

namespace BorelEquidecomposition.Euclidean.Fiber

variable {X G : Type*} [MeasurableSpace X] [Group G] [MulAction G X]
    [MeasurableConstSMul G X] {ν : Measure X} {P : Set X}

theorem expansion_cost (h : DomainExpansion G ν P) (hp : MeasurableSet P) (hf : ν P ≠ ∞) :
    ∃ S : Finset G, ∀ A ⊆ P, MeasurableSet A →
      min (ν.real A) (ν.real P - ν.real A) ≤ 4 * (ν.real (P ∩ motions S A) - ν.real A) := by
  classical
  obtain ⟨R,hr⟩ := h (1/4) (by norm_num) (by norm_num)
  let S := insert (1 : G) (R ∪ R.image (·⁻¹))
  refine ⟨S, ?_⟩
  intro A hA hm
  let B := P ∩ motions S A
  have hb : B ⊆ P := inter_subset_left
  have hmB : MeasurableSet B := hp.inter (measurableSet_motions _ hm)
  have hfB := measure_ne_top_of_subset hb hf
  change _ ≤ 4 * (ν.real B - ν.real A)
  by_cases hl : 2 * ν.real A ≤ ν.real P
  · have hc : P ∩ motions R A ⊆ B := by
      rintro x ⟨hx,g,hg,y,hy,rfl⟩
      exact ⟨hx,g, Finset.mem_insert_of_mem (Finset.mem_union_left _ hg),y,hy,rfl⟩
    have he := (hr A hA hm).trans (measureReal_mono hc hfB)
    apply (min_le_left _ _).trans
    rcases min_le_iff.mp he with he | he <;> linarith [measureReal_nonneg (μ := ν) (s := A)]
  · have hc : P ∩ motions R (P \ B) ⊆ P \ A := by
      rintro x ⟨hx,g,hg,y,⟨hy,hy'⟩,rfl⟩
      exact ⟨hx,fun hg' ↦ hy' ⟨hy, g⁻¹, Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hg)), _, hg', inv_smul_smul _ _⟩⟩
    have he := (hr (P \ B) sdiff_subset (hp.diff hmB)).trans
      (measureReal_mono hc (measure_ne_top_of_subset sdiff_subset hf))
    rw [measureReal_sdiff hb hmB hf, measureReal_sdiff hA hm hf] at he
    apply (min_le_right _ _).trans
    rcases min_le_iff.mp he with he | he <;> linarith [measureReal_mono hA hf]

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    {φ : Y ≃ᵐ ℝ × X} {I : Set ℝ} {C : Set Y}

def sec (φ : Y ≃ᵐ ℝ × X) (E : Set Y) (t : ℝ) : Set X :=
  Prod.mk t ⁻¹' (φ.symm ⁻¹' E)

theorem sec_meas (φ : Y ≃ᵐ ℝ × X) {E : Set Y} (hm : MeasurableSet E) (t : ℝ) :
    MeasurableSet (sec φ E t) := measurable_prodMk_left (φ.symm.measurable hm)

theorem sec_mono (φ : Y ≃ᵐ ℝ × X) {E F : Set Y} (h : E ⊆ F) (t : ℝ) :
    sec φ E t ⊆ sec φ F t := fun _ hx ↦ h hx

variable [SFinite ν]

theorem sec_int (hφ : MeasurePreserving φ μ (volume.prod ν))
    {E : Set Y} (hm : MeasurableSet E) (hf : μ E ≠ ∞) :
    Integrable (fun t ↦ ν.real (sec φ E t)) volume ∧
    (∫ t, ν.real (sec φ E t)) = μ.real E := by
  have hm' := φ.symm.measurable hm
  have he := (hφ.symm φ).measure_preimage hm.nullMeasurableSet
  have hf' := he.trans_ne hf
  refine ⟨Measure.integrable_measure_prodMk_left hm' hf', ?_⟩
  rw [measureReal_def, ← he, Measure.prod_apply hm']
  exact integral_toReal (measurable_measure_prodMk_left hm').aemeasurable
    (Measure.ae_measure_lt_top hm' hf')

theorem sec_measurable (φ : Y ≃ᵐ ℝ × X) {E : Set Y} (hm : MeasurableSet E) :
    Measurable (fun t ↦ ν.real (sec φ E t)) :=
  (measurable_measure_prodMk_left (φ.symm.measurable hm)).ennreal_toReal

/-- Round by comparing the fiber volume to half the ambient fiber.  The set
of selected parameters is measurable, and Fubini sums the costs. -/
theorem rounding (hφ : MeasurePreserving φ μ (volume.prod ν))
    (hc : ∀ x, x ∈ C ↔ (φ x).1 ∈ I ∧ (φ x).2 ∈ P)
    (hC : MeasurableSet C) (hfC : μ C ≠ ∞) (hf : ν P ≠ ∞)
    {E N : Set Y} (hm : MeasurableSet E) (hn : MeasurableSet N)
    (he : E ⊆ C) (hN : N ⊆ C)
    (cost : ∀ t ∈ I, min (ν.real (sec φ E t)) (ν.real P - ν.real (sec φ E t)) ≤
      4 * (ν.real (sec φ N t) - ν.real (sec φ E t))) :
    ∃ D : Set ℝ, MeasurableSet D ∧
      μ.real (E ∆ (C ∩ (fun x ↦ (φ x).1) ⁻¹' D)) ≤ 4 * (μ.real N - μ.real E) := by
  let D := {t | ν.real P ≤ 2 * ν.real (sec φ E t)}
  have hd : MeasurableSet D :=
    measurableSet_le measurable_const (measurable_const.mul (sec_measurable φ hm))
  refine ⟨D,hd,?_⟩
  let A := C ∩ (fun x ↦ (φ x).1) ⁻¹' D
  have ha : MeasurableSet A := hC.inter ((measurable_fst.comp φ.measurable) hd)
  have hdif : E ∆ A ⊆ C := symmDiff_subset_union.trans (union_subset he inter_subset_left)
  obtain ⟨h₁,e₁⟩ := sec_int hφ (hm.symmDiff ha) (measure_ne_top_of_subset hdif hfC)
  obtain ⟨h₂,e₂⟩ := sec_int hφ hn (measure_ne_top_of_subset hN hfC)
  obtain ⟨h₃,e₃⟩ := sec_int hφ hm (measure_ne_top_of_subset he hfC)
  change μ.real (E ∆ A) ≤ _
  rw [← e₁, ← e₂, ← e₃, ← integral_sub h₂ h₃, ← integral_const_mul]
  apply integral_mono h₁ ((h₂.sub h₃).const_mul 4)
  intro t
  change ν.real (sec φ (E ∆ A) t) ≤ 4 * (ν.real (sec φ N t) - ν.real (sec φ E t))
  have c (x : X) : φ.symm (t,x) ∈ C ↔ t ∈ I ∧ x ∈ P := by
    rw [hc, φ.apply_symm_apply]
  have a (x : X) : x ∈ sec φ A t ↔ (t ∈ I ∧ x ∈ P) ∧ t ∈ D := by
    change φ.symm (t,x) ∈ C ∧ (φ (φ.symm (t,x))).1 ∈ D ↔ _
    rw [c, φ.apply_symm_apply]
  have eq : sec φ (E ∆ A) t = sec φ E t ∆ sec φ A t := by
    simp only [sec, preimage_symmDiff]
  rw [eq]
  by_cases ht : t ∈ I
  · have hsub : sec φ E t ⊆ P := fun x hx ↦ ((c x).mp (he hx)).2
    refine le_trans ?_ (cost t ht)
    by_cases ht' : t ∈ D
    · have hfull : sec φ A t = P := by ext x; simp [a x, ht, ht']
      change ν.real P ≤ 2 * ν.real (sec φ E t) at ht'
      rw [hfull, symmDiff_of_le hsub, measureReal_sdiff hsub (sec_meas φ hm t) hf]
      exact le_min (by linarith) le_rfl
    · have hempty : sec φ A t = ∅ := by ext x; simp [a x, ht']
      change ¬ ν.real P ≤ 2 * ν.real (sec φ E t) at ht'
      rw [hempty, Set.symmDiff_def]
      simp only [sdiff_empty, empty_sdiff, union_empty]
      exact le_min le_rfl (by linarith)
  · have hz (F : Set Y) (hF : F ⊆ C) : sec φ F t = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx ↦ ht ((c x).mp (hF hx)).1
    rw [hz E he, hz N hN, hz A inter_subset_left]
    simp

end BorelEquidecomposition.Euclidean.Fiber
