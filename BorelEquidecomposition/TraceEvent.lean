module

public import BorelEquidecomposition.TraceRank
public import BorelEquidecomposition.SpinSchur
public import BorelEquidecomposition.SpinAvoid
public import BorelEquidecomposition.SpinVolume
public import BorelEquidecomposition.Harmonic

/-! A single exceptional set per degree works for every vector.
Four independent Haar rotations then suffice for all large degrees. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Metric
namespace BorelEquidecomposition.Angular.Harmonic
namespace Frame
variable {n d : ℕ} (b : Frame n d)

def block (S : Finset (Fin d)) (g : K) :=
  ∑ i ∈ S, ∑ j ∈ S, b.corr i j g ^ 2

def bad (t : Fin d → ℝ) := {g | (1:ℝ)/4 ≤ b.block (high t) g}

theorem block_integrable (S : Finset (Fin d)) : Integrable (b.block S) km := by
  unfold block
  simp only [sq]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => b.corr_int i j i j

theorem block_mean (S : Finset (Fin d)) :
    (∫ g, b.block S g ∂km) = (S.card:ℝ)^2 / (d:ℝ) := by
  simp only [block,sq]
  rw [integral_finsetSum S (fun i _ => integrable_finsetSum S fun j _ => b.corr_int i j i j)]
  have ht (i : Fin d) := integral_finsetSum S (fun j _ => b.corr_int i j i j)
  simp_rw [ht]
  unfold corr km
  simp [b.schur]
  ring

theorem bad_measure (t : Fin d → ℝ) (hd : n+1 ≤ d) :
    km.real (b.bad t) ≤ 4 * ((high t).card:ℝ)^2 / (n+1:ℝ) := by
  have h := mul_meas_ge_le_integral_of_nonneg (f := b.block (high t))
    (Filter.Eventually.of_forall fun g => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _) (b.block_integrable (high t)) (1/4)
  rw [b.block_mean] at h
  have hd' : (n:ℝ)+1 ≤ d := by exact_mod_cast hd
  have hh := h.trans (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hd')
  unfold bad
  rw [mul_div_assoc]
  linarith

theorem bad_fourth (t : Fin d → ℝ)
    (he : ∀ i, ∑ s ∈ Free.shell 1, move s (b.v i) = (6*t i) • b.v i)
    (hd : n+1 ≤ d) {c : ℝ} (hc : 0 < c)
    (vol : ∀ x : K, ∀ r : ℝ, 0 < r → r ≤ 1 → c*r^3 ≤ km.real (ball x r)) :
    km.real (b.bad t)^4 ≤ (4^4 * (rankConst c)^2)/((n:ℝ)+1)^2 := by
  have hr := b.rank_high t he b.schur hd hc vol
  have hsq := pow_le_pow_left₀ (by positivity) hr 2
  apply (pow_le_pow_left₀ measureReal_nonneg (b.bad_measure t hd) 4).trans
  rw [div_pow]
  have hn : (0:ℝ) < n + 1 := by positivity
  field_simp
  linarith

end Frame

theorem eventual_displacement :
    ∃ (N : ℕ) (S : Finset K), ∀ n ≥ N, ∀ f ∈ H n, 0 < pair f f →
      (∀ k ∈ S, pair (f - move k f) (f - move k f) ≤ (1/10000) * pair f f) → False := by
  classical
  obtain ⟨c,hc,hvol⟩ := spinProb_ball
  choose b t he using eigenframe
  obtain ⟨W,N,hw⟩ := four_avoid (fun n => (b n).bad (t n)) (4^4 * (rankConst c)^2)
    (fun n => (b n).bad_fourth (t n) (he n) (finrank_H_lower n) hc hvol)
  refine ⟨N,Free.shell 1 ∪ W,?_⟩
  intro n hn f hf hp h
  obtain ⟨g,hg,havoid⟩ := hw n hn
  exact havoid (high_event (b n) (t n) (he n) f hf hp
    (fun s hs => h s (Finset.mem_union_left _ hs)) g (h g (Finset.mem_union_right _ hg)))

theorem energy_gap : ∃ Q : Finset Rot, EnergyGap Q (1/100) := by
  obtain ⟨N,S,h⟩ := eventual_displacement
  exact energyGap_of_eventual_displacement N S h

end BorelEquidecomposition.Angular.Harmonic
