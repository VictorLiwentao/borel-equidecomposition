module

public import BorelEquidecomposition.SpinEigen

/-!
# Compression to the large eigenvalues

A vector nearly fixed by the six rotations has little energy below
eigenvalue 0.99. If one more rotation almost fixes the vector, its
compression to the high eigenspace has a large matrix coefficient.
This forces the sum of the squared entries of that block to be at
least one quarter.
-/

@[expose] public section
noncomputable section
namespace BorelEquidecomposition.Angular.Harmonic
open Free

def high {d : ℕ} (t : Fin d → ℝ) : Finset (Fin d) :=
  Finset.univ.filter fun i => 0.99 ≤ t i

lemma pair_diff (x y : C(Ω,ℝ)) :
    pair (x-y) (x-y) = pair x x + pair y y - 2 * pair x y := by
  simp only [map_sub, LinearMap.sub_apply, pair_comm y x]
  ring

lemma move_diff (s : K) (f : C(Ω,ℝ)) :
    pair (f - move s f) (f - move s f) = 2 * pair f f - 2 * pair f (move s f) := by
  rw [pair_diff, move_pair, ← two_mul]

lemma eigen_le_one {f : C(Ω,ℝ)} {t : ℝ}
    (hf : pair f f = 1) (he : ∑ s ∈ shell 1, move s f = (6*t) • f) :
    t ≤ 1 := by
  have ht := Finset.sum_nonneg (s := shell 1)
    (fun s _ => pair_nonneg (f - move s f))
  simp only [move_diff, Finset.sum_sub_distrib, Finset.sum_const, ← Finset.mul_sum,
    ← map_sum, he, map_smul, smul_eq_mul, hf, card_shell 0, nsmul_eq_mul] at ht
  norm_num at ht
  linarith

variable {n d : ℕ} (b : Frame n d) (t : Fin d → ℝ)
  (he : ∀ i, ∑ s ∈ shell 1, move s (b.v i) = (6*t i) • b.v i)

include he in
lemma eigen_avg (f : C(Ω,ℝ)) (hf : f ∈ H n) :
    (∑ s ∈ shell 1, pair f (move s f)) =
      ∑ i, 6*t i * pair f (b.v i)^2 := by
  rw [← map_sum, b.parseval hf]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← shell_pair, he i, map_smul, LinearMap.smul_apply, smul_eq_mul, pair_comm (b.v i) f]
  ring

include he in
lemma weighted_energy (f : C(Ω,ℝ)) (hf : f ∈ H n)
    (h : ∀ s ∈ shell 1, pair (f - move s f) (f - move s f) ≤ (1/10000) * pair f f) :
    (∑ i, 6*t i * pair f (b.v i)^2) ≥ 5.9997 * pair f f := by
  have hsum := Finset.sum_le_card_nsmul _ _ _ h
  simp only [move_diff, Finset.sum_sub_distrib, Finset.sum_const, ← Finset.mul_sum,
    eigen_avg b t he f hf, card_shell 0, nsmul_eq_mul] at hsum
  norm_num at hsum
  linarith

include he in
lemma high_energy (f : C(Ω,ℝ)) (hf : f ∈ H n)
    (h : ∀ s ∈ shell 1, pair (f - move s f) (f - move s f) ≤ (1/10000) * pair f f) :
    (0.99 : ℝ) * pair f f ≤ ∑ i ∈ high t, pair f (b.v i)^2 := by
  have hwt := weighted_energy b t he f hf h
  have hpoint (i : Fin d) :
      6*t i * pair f (b.v i)^2 ≤ 5.94 * pair f (b.v i)^2 +
        (if 0.99 ≤ t i then 0.06 * pair f (b.v i)^2 else 0) := by
    by_cases hi : 0.99 ≤ t i
    · rw [ite_eq_left hi]
      have ht : t i ≤ 1 := eigen_le_one (by simp [b.ortho]) (he i)
      linarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg (pair f (b.v i)))]
    · rw [ite_eq_right hi]
      linarith only [mul_le_mul_of_nonneg_right (le_of_not_ge hi) (sq_nonneg (pair f (b.v i)))]
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpoint i)
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.mul_sum,
      ← Finset.mul_sum, ← b.square hf] at hh
  unfold high
  linarith only [hwt, hh, pair_nonneg f]


def part (f : C(Ω,ℝ)) (I : Finset (Fin d)) : C(Ω,ℝ) :=
  ∑ i ∈ I, pair f (b.v i) • b.v i

lemma part_coeff (f : C(Ω,ℝ)) (I : Finset (Fin d)) {j : Fin d} (hj : j ∈ I) :
    pair (part b f I) (b.v j) = pair f (b.v j) := by
  simp [part, map_sum, LinearMap.sum_apply, b.ortho, hj]

lemma part_square (f : C(Ω,ℝ)) (I : Finset (Fin d)) :
    pair (part b f I) (part b f I) = ∑ i ∈ I, pair f (b.v i)^2 := by
  conv_lhs => rhs; unfold part
  rw [map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [map_smul, smul_eq_mul, part_coeff b f I hi, sq]

lemma part_error (f : C(Ω,ℝ)) (I : Finset (Fin d)) :
    pair (f - part b f I) (f - part b f I) = pair f f - pair (part b f I) (part b f I) := by
  have e : pair f (part b f I) = pair (part b f I) (part b f I) := by
    rw [part_square]
    simp [part, map_sum, sq]
  rw [pair_diff, e]
  ring

lemma pair_weighted (x y : C(Ω,ℝ)) : 16 * pair x y ≤ 64 * pair x x + pair y y := by
  have h := pair_nonneg ((8 : ℝ) • x - y)
  rw [pair_diff] at h
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h
  linarith

/-- Replacing the tested vector on both sides by its projection costs
at most half its energy. -/
lemma part_correlation (f : C(Ω,ℝ)) (I : Finset (Fin d))
    (hp : 0 < pair f f) (hi : 0.99 * pair f f ≤ ∑ i ∈ I, pair f (b.v i)^2)
    (g : K) (hg : pair (f - move g f) (f - move g f) ≤ (1/10000) * pair f f) :
    pair f f / 2 ≤ pair (move g (part b f I)) (part b f I) := by
  let u := part b f I
  have h₁ := pair_weighted (f-u) (move g f)
  rw [move_pair, part_error] at h₁
  have h₂ := pair_weighted (move g (f-u)) u
  rw [move_pair, part_error] at h₂
  rw [← part_square] at hi
  rw [move_diff] at hg
  have hmax := pair_nonneg (f-u)
  rw [part_error] at hmax
  rw [map_sub, LinearMap.sub_apply, pair_comm u (move g f)] at h₁
  rw [map_sub, map_sub, LinearMap.sub_apply] at h₂
  linarith only [hp, hi, hg, hmax, h₁, h₂]

lemma block_sq (f : C(Ω,ℝ)) (I : Finset (Fin d)) (g : K) :
    pair (move g (part b f I)) (part b f I) ^ 2 ≤
      pair (part b f I) (part b f I) ^ 2 *
        ∑ i ∈ I, ∑ j ∈ I, pair (move g (b.v i)) (b.v j) ^ 2 := by
  let a (ij : Fin d × Fin d) := pair f (b.v ij.1) * pair f (b.v ij.2)
  let M (ij : Fin d × Fin d) := pair (move g (b.v ij.1)) (b.v ij.2)
  have e : pair (move g (part b f I)) (part b f I) =
      ∑ ij ∈ I ×ˢ I, a ij * M ij := by
    rw [Finset.sum_product, Finset.sum_comm]
    simp only [part, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp [a, M]
    ring
  have ha : ∑ ij ∈ I ×ˢ I, a ij ^ 2 = pair (part b f I) (part b f I) ^ 2 := by
    rw [Finset.sum_product, part_square, sq, Finset.sum_mul]
    simp only [a, mul_pow, Finset.mul_sum]
  have h := Finset.sum_mul_sq_le_sq_mul_sq (I ×ˢ I) a M
  rw [← e, ha, Finset.sum_product] at h
  exact h


include he in
theorem high_event (f : C(Ω,ℝ)) (hf : f ∈ H n) (hp : 0 < pair f f)
    (h : ∀ s ∈ shell 1, pair (f - move s f) (f - move s f) ≤ (1/10000) * pair f f)
    (g : K) (hg : pair (f - move g f) (f - move g f) ≤ (1/10000) * pair f f) :
    1/4 ≤ ∑ i ∈ high t, ∑ j ∈ high t, pair (move g (b.v i)) (b.v j) ^ 2 := by
  let u := part b f (high t)
  have hcorr : pair f f / 2 ≤ pair (move g u) u :=
    part_correlation b f (high t) hp (high_energy b t he f hf h) g hg
  have hmax := pair_nonneg (f-u)
  rw [part_error] at hmax
  have hsq : pair u u ^ 2 ≤ pair f f ^ 2 :=
    pow_le_pow_left₀ (pair_nonneg _) (sub_nonneg.mp hmax) _
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  calc
    _ = (pair f f / 2)^2 := by ring
    _ ≤ pair (move g u) u ^ 2 := pow_le_pow_left₀ (by positivity) hcorr _
    _ ≤ _ := (block_sq b f (high t) g).trans
      (mul_le_mul_of_nonneg_right hsq (by positivity))

end BorelEquidecomposition.Angular.Harmonic
