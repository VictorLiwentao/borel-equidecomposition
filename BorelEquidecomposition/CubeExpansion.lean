module

public import BorelEquidecomposition.CoordinateMix
public import BorelEquidecomposition.FiberExpansion
public import BorelEquidecomposition.Uniform

/-! Ascending one dimension. Use the lower-dimensional motions on
each fiber, together with one quarter turn in a coordinate plane. -/
@[expose] public section
open MeasureTheory Set Metric
open scoped ENNReal symmDiff
namespace BorelEquidecomposition.Euclidean

theorem expansion_succ (d : ℕ) [NeZero d]
    (h : ExpansionPrinciple (Direct d) (volume : Measure (Rn d))) :
    ExpansionPrinciple (Direct (d+1)) (volume : Measure (Rn (d+1))) := by
  classical
  obtain ⟨S,hS⟩ := approx_cylinder d (h _ (compact_cube d) (interior_cube d))
    (compact_cube d) (interior_cube d)
  let P := cube (d+1)
  let T := insert 1 (insert (swapEnds d) S)
  have hp : IsCompact P := compact_cube _
  have hi : (interior P).Nonempty := interior_cube _
  have hf : volume P ≠ ∞ := hp.measure_lt_top.ne
  have hv : 0 < volume.real P := ENNReal.toReal_pos
    ((isOpen_interior.measure_pos volume hi).trans_le (measure_mono interior_subset)).ne' hf
  suffices hh : DomainExpansion (Direct (d+1)) volume P from hh.all_compact hp hi
  refine DomainExpansion.of_growth (S := T) (c := (13 * volume.real P)⁻¹)
    hp.measurableSet hf hv (by positivity) ?_
  intro E he hm
  obtain ⟨D,hD,hc⟩ := hS E he hm
  have ht : P ∩ motions S E ⊆ P ∩ motions T E := by
    rintro x ⟨hx,g,hg,y,hy,hxy⟩
    exact ⟨hx,g,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hg),y,hy,hxy⟩
  have hh : E ⊆ P ∩ motions T E := fun x hx =>
    ⟨he hx,1,Finset.mem_insert_self _ _,x,hx,one_smul _ _⟩
  have hmove : ∀ x ∈ E, swapEnds d • x ∈ P ∩ motions T E := by
    intro x hx
    exact ⟨(swap_cube d x).mpr (he hx),swapEnds d,
      Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),x,hx,rfl⟩
  refine growth_of_cylinder hf hv hm hh inter_subset_left inter_subset_left
    hmove (independent_turn d hD) (hc.trans ?_)
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub (measureReal_mono ht (measure_ne_top_of_subset inter_subset_left hf)) le_rfl)
    (by norm_num)

end BorelEquidecomposition.Euclidean
