module

public import BorelEquidecomposition.FiberExpansionBase
public import BorelEquidecomposition.Split

/-!
# Expansion forces proximity to a cylinder

Lift a common finite set of motions on the lower-dimensional cube to every
fiber of the larger cube. The extra volume reached by these motions bounds
the distance to a cylinder determined by the first coordinate.
-/
@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped ENNReal symmDiff

namespace BorelEquidecomposition.Euclidean

open Fiber

theorem approx_cylinder (d : ℕ) (h : DomainExpansion (Direct d) volume (cube d))
    (hc : IsCompact (cube d)) (_hi : (interior (cube d)).Nonempty) :
    ∃ S : Finset (Direct (d+1)), ∀ E ⊆ cube (d+1), MeasurableSet E →
      ∃ D : Set ℝ, MeasurableSet D ∧
        (volume : Measure (Rn (d+1))).real
          (E ∆ (cube (d+1) ∩ (fun x ↦ (split d x).1) ⁻¹' D)) ≤
        4 * ((volume : Measure (Rn (d+1))).real (cube (d+1) ∩ motions S E) -
          (volume : Measure (Rn (d+1))).real E) := by
  classical
  let I := Icc (-1 : ℝ) 1
  have hφ : MeasurePreserving (split d) volume (volume.prod volume) := split_preserving d
  have hex (x : Rn (d+1)) :
      x ∈ cube (d+1) ↔ (split d x).1 ∈ I ∧ (split d x).2 ∈ cube d := by
    rw [split_cube, abs_le]
    rfl
  have hcub : cube (d+1) = split d ⁻¹' (I ×ˢ cube d) := Set.ext hex
  have hm : MeasurableSet (I ×ˢ cube d) := measurableSet_Icc.prod hc.measurableSet
  have hm' : MeasurableSet (cube (d+1)) := hcub.symm ▸ (split d).measurable hm
  have hf : volume (cube (d+1)) ≠ ∞ := by
    rw [hcub, hφ.measure_preimage hm.nullMeasurableSet, Measure.prod_prod]
    exact ENNReal.mul_ne_top isCompact_Icc.measure_lt_top.ne hc.measure_lt_top.ne
  obtain ⟨S,hS⟩ := expansion_cost h hc.measurableSet hc.measure_lt_top.ne
  refine ⟨S.image (lift d), ?_⟩
  intro E he hE
  refine rounding hφ hex hm' hf hc.measure_lt_top.ne hE
    (hm'.inter (measurableSet_motions _ hE)) he inter_subset_left ?_
  intro t ht
  let A := sec (split d) E t
  let B := sec (split d) (cube (d+1) ∩ motions (S.image (lift d)) E) t
  have hs (x : Rn d) : (split d).symm (t,x) ∈ cube (d+1) ↔ x ∈ cube d := by
    rw [hex, (split d).apply_symm_apply]
    exact and_iff_right ht
  have ha : A ⊆ cube d := fun x hx ↦ (hs x).mp (he hx)
  have hb : B ⊆ cube d := fun x hx ↦ (hs x).mp hx.1
  have hreach : cube d ∩ motions S A ⊆ B := by
    rintro x ⟨hx,g,hg,y,hy,rfl⟩
    refine ⟨(hs _).mpr hx, lift d g, Finset.mem_image_of_mem _ hg,
      (split d).symm (t,y), hy, ?_⟩
    apply (split d).injective
    rw [split_lift, (split d).apply_symm_apply, (split d).apply_symm_apply]
  have hle := measureReal_mono (μ := volume) hreach
    (measure_ne_top_of_subset hb hc.measure_lt_top.ne)
  exact (hS A ha (sec_meas _ hE _)).trans
    (mul_le_mul_of_nonneg_left (sub_le_sub hle le_rfl) (by norm_num))

end BorelEquidecomposition.Euclidean
