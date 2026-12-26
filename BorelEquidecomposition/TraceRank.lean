module

public import BorelEquidecomposition.TracePacking
public import BorelEquidecomposition.TraceLip
public import BorelEquidecomposition.SpinEigenBound
public import BorelEquidecomposition.SpinCont

/-! The number of eigenvalues close to one grows at most as the fourth
root of the frequency. We pack the quaternion group at scale 5^(-j).
The basis is orthonormal for spherical probability. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Metric
namespace BorelEquidecomposition.Angular.Harmonic
open Free

abbrev km := (spinProb : Measure K)

def samples (j : ℕ) := Free.shell (2 * (j+1))

theorem samples_size (j : ℕ) : (5:ℝ)^(2*(j+1)) ≤ (samples j).card := by
  unfold samples
  rw [show 2*(j+1) = (2*j+1)+1 by omega,Free.card_shell,pow_succ]
  push_cast
  nlinarith [show 0 < (5:ℝ)^(2*j+1) by positivity]

theorem samples_sep (j : ℕ) : ∀ x ∈ samples j, ∀ y ∈ samples j,
    x ≠ y → ((5:ℝ)^(j+1))⁻¹ ≤ dist x y := by
  intro x hx y hy e
  have hs := Free.separated hx hy e
  rwa [inv_pow,pow_mul,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)] at hs

namespace Frame
variable {n d : ℕ} (b : Frame n d)

def Orthogonal : Prop :=
  ∀ i j k l, (∫ g : K, pair (move g (b.v i)) (b.v j) * pair (move g (b.v k)) (b.v l) ∂km) =
    if i=k ∧ j=l then 1 / (d:ℝ) else 0

def corr (i j : Fin d) (g : K) := pair (move g (b.v i)) (b.v j)
def tr (S : Finset (Fin d)) (g : K) := ∑ i ∈ S, b.corr i i g
def av (S : Finset (Fin d)) (g : K) := b.tr S g / S.card

theorem cont_corr (i j : Fin d) : Continuous (b.corr i j) := cont_pair_move _ _

theorem cont_tr (S : Finset (Fin d)) : Continuous (b.tr S) :=
  continuous_finsetSum _ fun i _ => b.cont_corr i i

theorem cont_av (S : Finset (Fin d)) : Continuous (b.av S) := (b.cont_tr S).div_const _

theorem corr_int (i j k l : Fin d) :
    Integrable (fun g => b.corr i j g * b.corr k l g) km :=
  ((b.cont_corr i j).mul (b.cont_corr k l)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem tr_sq (ho : b.Orthogonal) (S : Finset (Fin d)) :
    (∫ g, b.tr S g ^ 2 ∂km) = S.card * (1 / (d:ℝ)) := by
  simp only [tr,sq,Finset.sum_mul,Finset.mul_sum]
  rw [integral_finsetSum S (fun i _ => integrable_finsetSum S fun j _ => b.corr_int j j i i)]
  have ht (i : Fin d) := integral_finsetSum S (fun j _ => b.corr_int j j i i)
  simp_rw [ht]
  unfold Orthogonal at ho
  unfold corr
  simp [ho]

theorem av_sq (ho : b.Orthogonal) (S : Finset (Fin d)) (hs : S.Nonempty)
    (hd : n+1 ≤ d) :
    (∫ g, b.av S g ^ 2 ∂km) ≤ 1 / ((S.card : ℝ) * (n+1:ℝ)) := by
  have hp : (0:ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr hs
  have hp' : (n:ℝ) + 1 ≤ d := by exact_mod_cast hd
  have dp : (0:ℝ) < d := by linarith [Nat.cast_nonneg (α := ℝ) n]
  simp only [av,div_pow,integral_div,b.tr_sq ho]
  field_simp
  exact hp'

theorem av_le (S : Finset (Fin d)) (hs : S.Nonempty) (x : K) :
    b.av S x ≤ 1 := by
  have hp : (0:ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr hs
  apply (div_le_iff₀ hp).mpr
  rw [one_mul]
  unfold tr corr
  simpa only [Finset.sum_const,nsmul_eq_mul,mul_one] using
    (Finset.sum_le_sum (s := S) (fun i _ => (abs_le.mp
      (diag_bound (show pair (b.v i) (b.v i) = 1 by simp [b.ortho]) x)).2))

theorem av_lip (S : Finset (Fin d)) (hs : S.Nonempty) (x y : K) :
    b.av S x - b.av S y ≤ 20 * (n+1:ℝ) * dist x y := by
  have hp : (0:ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr hs
  unfold av tr corr
  rw [← sub_div,div_le_iff₀ hp,← Finset.sum_sub_distrib,mul_comm _ (S.card:ℝ)]
  simpa only [Finset.sum_const,nsmul_eq_mul] using
    (Finset.sum_le_sum (s := S) (fun i _ => diag_lip (b.mem i) (by simp [b.ortho]) x y))

variable (t : Fin d → ℝ)
  (he : ∀ i, ∑ s ∈ Free.shell 1, move s (b.v i) = (6*t i) • b.v i)

include he in
theorem av_lower (hs : (high t).Nonempty) (j : ℕ) :
    (samples j).card * (98/100:ℝ)^(2*(j+1)) ≤ ∑ x ∈ samples j, b.av (high t) x := by
  have hp : (0:ℝ) < (high t).card := by exact_mod_cast Finset.card_pos.mpr hs
  unfold av tr corr
  rw [← Finset.sum_div,le_div_iff₀ hp,Finset.sum_comm,mul_comm _ ((high t).card:ℝ)]
  have e : (98/100:ℝ) = 0.98 := by norm_num
  rw [e]
  simpa only [Finset.sum_const,nsmul_eq_mul,samples] using
    (Finset.sum_le_sum (s := high t) (fun i hi => eigen_shell_lower
      (by simp [b.ortho] : pair (b.v i) (b.v i) = 1) (he i) (Finset.mem_filter.mp hi).2 (2*(j+1))))

include he in
theorem rank_high (ho : b.Orthogonal) (hd : n+1 ≤ d) {c : ℝ} (hc : 0 < c)
    (vol : ∀ x : K, ∀ r : ℝ, 0 < r → r ≤ 1 → c*r^3 ≤ km.real (ball x r)) :
    ((high t).card : ℝ)^4 ≤ rankConst c * (n+1:ℝ) := by
  rcases (high t).eq_empty_or_nonempty with hz|hs
  · rw [hz,Finset.card_empty,Nat.cast_zero,zero_pow (by decide : 4 ≠ 0)]
    unfold rankConst
    positivity
  have hp : (0:ℝ) < (high t).card := by exact_mod_cast Finset.card_pos.mpr hs
  exact rank_bound hc vol samples samples_size samples_sep n hp
    (((b.cont_av _).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (b.av_sq ho _ hs hd) (b.av_le _ hs) (b.av_lip _ hs) (b.av_lower t he hs)

end Frame
end BorelEquidecomposition.Angular.Harmonic
