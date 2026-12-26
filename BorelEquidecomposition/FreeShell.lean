module

public import BorelEquidecomposition.FreeWords
public import BorelEquidecomposition.SpinBase

/-!
# Reduced shells in the group of unit quaternions

A product of length `n` has integral coordinates divided by `√5 ^ n`.
This gives the separation estimate. Left multiplication by a generator
either adds an initial letter or cancels one. Counting those two cases
gives the shell recurrence for any additive test function.
-/

@[expose] public section
noncomputable section
open Function Metric
open scoped Classical
namespace BorelEquidecomposition.Angular.Free

/-- Coordinatewise embedding of integral quaternions. -/
def castZ : ZQ →+* Quaternion ℝ where
  toFun x := ⟨x.re, x.imI, x.imJ, x.imK⟩
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp
  map_mul' a b := by ext <;> simp [sub_eq_add_neg]

lemma cast_normSq (x : ZQ) : Quaternion.normSq (castZ x) = ((Quaternion.normSq x : ℤ) : ℝ) := by
  rw [Quaternion.normSq_def', Quaternion.normSq_def']
  change (x.re : ℝ)^2 + (x.imI : ℝ)^2 + (x.imJ : ℝ)^2 + (x.imK : ℝ)^2 = _
  push_cast
  rfl

lemma one_le_norm {x : ZQ} (hx : x ≠ 0) : 1 ≤ ‖castZ x‖ := by
  have hp : 0 < Quaternion.normSq x :=
    lt_of_le_of_ne Quaternion.normSq_nonneg (Quaternion.normSq_ne_zero.mpr hx).symm
  have hh : (1:ℝ) ≤ Quaternion.normSq (castZ x) := by
    rw [cast_normSq]
    exact_mod_cast (show (1:ℤ) ≤ Quaternion.normSq x by omega)
  rw [Quaternion.normSq_eq_norm_mul_self] at hh
  nlinarith [norm_nonneg (castZ x)]

lemma gen_norm_real (i : Letter) : ‖castZ (gen i)‖ = Real.sqrt 5 := by
  have h := cast_normSq (gen i)
  rw [Quaternion.normSq_eq_norm_mul_self, gen_norm] at h
  norm_num at h
  rw [← Real.sqrt_sq (norm_nonneg _), sq, h]

def step (i : Letter) : K :=
  ⟨(Real.sqrt 5)⁻¹ • castZ (gen i), mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), gen_norm_real, inv_mul_cancel₀ (by positivity)])⟩

lemma step_cancel (i : Letter) : step (bar i) * step i = 1 := by
  apply Subtype.ext
  change ((Real.sqrt 5)⁻¹ • castZ (gen (bar i))) * ((Real.sqrt 5)⁻¹ • castZ (gen i)) =
    (1 : Quaternion ℝ)
  rw [smul_mul_assoc, mul_smul_comm, ← map_mul, gen_cancel, smul_smul,
    ← sq, inv_pow, Real.sq_sqrt (by norm_num)]
  have e : castZ 5 = (5:ℝ) • (1 : Quaternion ℝ) := by
    rw [map_ofNat, Algebra.smul_def, mul_one, map_ofNat]
  rw [e, inv_smul_smul₀ (by norm_num : (5 : ℝ) ≠ 0)]

def eval : Word → K
  | [] => 1
  | i :: w => step i * eval w

lemma eval_coe {n : ℕ} {w : Word} (hw : w ∈ words n) :
    (eval w).val = ((Real.sqrt 5)⁻¹ ^ n) • castZ (prodZ w) := by
  induction n generalizing w with
  | zero =>
    rw [Finset.mem_singleton.mp hw, eval, prodZ, map_one, pow_zero, one_smul]
    rfl
  | succ n ih =>
    obtain ⟨u, hu, i, _, rfl⟩ := cons_words hw
    change ((Real.sqrt 5)⁻¹ • castZ (gen i)) * (eval u).val = _
    rw [ih hu, smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_succ', ← map_mul, prodZ]

lemma eval_dist {n : ℕ} {w u : Word} (hw : w ∈ words n) (hu : u ∈ words n) (hne : w ≠ u) :
    (Real.sqrt 5)⁻¹ ^ n ≤ dist (eval w) (eval u) := by
  have ne : prodZ w - prodZ u ≠ 0 := sub_ne_zero.mpr fun e => hne (prodZ_inj n hw hu e)
  change _ ≤ dist (eval w).val (eval u).val
  rw [dist_eq_norm_sub, eval_coe hw, eval_coe hu, ← smul_sub, ← map_sub,
    norm_smul, Real.norm_of_nonneg (by positivity)]
  exact le_mul_of_one_le_right (by positivity) (one_le_norm ne)

lemma eval_inj (n : ℕ) : Set.InjOn eval ↑(words n) := by
  intro w hw u hu e
  by_contra hne
  have hd := eval_dist hw hu hne
  rw [e, dist_self] at hd
  exact (not_lt_of_ge hd) (by positivity)


/-- All reduced words of the indicated length as unit quaternions. -/
def shell (n : ℕ) : Finset K := (words n).image eval

@[simp] theorem shell_zero : shell 0 = {1} := by simp [shell, words, eval]

theorem card_shell (n : ℕ) : (shell (n+1)).card = 6 * 5^n := by
  unfold shell
  rw [Finset.card_image_of_injOn (eval_inj _), card_words]

theorem separated {n : ℕ} {x y : K} (hx : x ∈ shell n) (hy : y ∈ shell n) (hne : x ≠ y) :
    (Real.sqrt 5)⁻¹ ^ n ≤ dist x y := by
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
  exact eval_dist hw hu (fun e => hne (congrArg eval e))

lemma mem_shell_one {x : K} : x ∈ shell 1 ↔ ∃ i, step i = x := by
  constructor
  · intro hx
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨t, ht, i, _, rfl⟩ := cons_words hw
    rw [Finset.mem_singleton.mp ht, eval, eval, mul_one]
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    refine Finset.mem_image.mpr ⟨[i], ?_, by simp [eval]⟩
    rw [words, words, Finset.singleton_biUnion]
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

theorem shell_one_inv (s : K) : s⁻¹ ∈ shell 1 ↔ s ∈ shell 1 := by
  have hi (x : K) (hx : x ∈ shell 1) : x⁻¹ ∈ shell 1 := by
    obtain ⟨i, rfl⟩ := mem_shell_one.mp hx
    exact mem_shell_one.mpr ⟨bar i, eq_inv_of_mul_eq_one_left (step_cancel i)⟩
  exact ⟨fun h => by simpa only [inv_inv] using hi _ h, hi _⟩

variable {V : Type*} [AddCommMonoid V]

lemma shell_eq_sum (f : K → V) (n : ℕ) :
    ∑ x ∈ shell n, f x = ∑ w ∈ words n, f (eval w) :=
  Finset.sum_image (eval_inj n)

lemma sum_shell_one (f : K → V) : ∑ s ∈ shell 1, f s = ∑ i : Letter, f (step i) := by
  rw [shell_eq_sum, sum_words]
  simp [words, allowed, eval]

lemma sum_with_cancellation (f : K → V) {n : ℕ} {u : Word} (hu : u ∈ words (n+1)) :
    ∑ i : Letter, f (step i * eval u) =
      (∑ i ∈ allowed u, f (eval (i :: u))) + f (eval u.tail) := by
  obtain ⟨w, _, j, _, rfl⟩ := cons_words hu
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (bar j))]
  simp only [eval, allowed, List.tail_cons, ← mul_assoc, step_cancel, one_mul]

/-- Radial convolution for the degree-six tree, including the exceptional
coefficient at radius zero. -/
theorem shell_sum (f : K → V) (n : ℕ) :
    ∑ s ∈ shell 1, ∑ x ∈ shell (n+1), f (s*x) =
    (∑ z ∈ shell (n+2), f z) + (if n = 0 then 6 else 5 : ℕ) • ∑ y ∈ shell n, f y := by
  rw [Finset.sum_comm, shell_eq_sum, shell_eq_sum _ (n+2), shell_eq_sum _ n,
    sum_words (fun w => f (eval w)) (n+1), ← sum_tail (fun w => f (eval w)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [sum_shell_one]
  exact sum_with_cancellation f hu



/-- An eigenvalue near one gives slowly decaying averages on all reduced
shells. We compare consecutive terms without dividing by a term. -/
theorem recurrence_lower {t : ℝ} {a : ℕ → ℝ} (ht : 0.99 ≤ t) (h0 : a 0 = 1)
    (h1 : a 1 = t) (hr : ∀ n, 6*t*a (n+1) = 5*a (n+2) + a n) (n : ℕ) :
    0.98 ^ n ≤ a n := by
  have h (m : ℕ) : 0.98 ^ m ≤ a m ∧ 0.98 * a m ≤ a (m+1) := by
    induction m with
    | zero => rw [h0, h1]; constructor <;> linarith
    | succ m ih =>
      have hb : 0.98 ^ (m+1) ≤ a (m+1) := by
        rw [pow_succ']
        exact le_trans (mul_le_mul_of_nonneg_left ih.1 (by norm_num)) ih.2
      refine ⟨hb, ?_⟩
      have hp : 0 ≤ a (m+1) := le_trans (by positivity) hb
      linarith only [mul_le_mul_of_nonneg_right ht hp, hr m, ih.2, hp]
  exact (h n).1

lemma shell_card_succ (n : ℕ) :
    (shell (n+1)).card = (if n = 0 then 6 else 5 : ℕ) * (shell n).card := by
  cases n with
  | zero => simp [card_shell]
  | succ n => rw [card_shell, card_shell, ite_eq_right (Nat.succ_ne_zero _), pow_succ]; ring

lemma shell_card_pos (n : ℕ) : 0 < ((shell n).card : ℝ) := by
  cases n with
  | zero => simp
  | succ n => rw [card_shell]; positivity

/-- Scalar form of the shell bound, normalized by the value at identity. -/
theorem shell_lower (f : K → ℝ) {t : ℝ} (ht : 0.99 ≤ t) (h0 : f 1 = 1)
    (h : ∀ x : K, ∑ s ∈ shell 1, f (s*x) = 6*t*f x) (n : ℕ) :
    (shell n).card * (0.98 : ℝ)^n ≤ ∑ x ∈ shell n, f x := by
  let a (m : ℕ) : ℝ := (∑ x ∈ shell m, f x) / (shell m).card
  have he (m : ℕ) : ∑ x ∈ shell m, f x = (shell m).card * a m :=
    (mul_div_cancel₀ _ (shell_card_pos m).ne').symm
  have hzero : a 0 = 1 := by simp [a, h0]
  have hone : a 1 = t := by
    have h' := h 1
    simp only [mul_one] at h'
    unfold a
    rw [h', h0, card_shell 0]
    norm_num
  have hr (m : ℕ) : 6*t*a (m+1) = 5*a (m+2) + a m := by
    have hs := shell_sum f m
    rw [Finset.sum_comm] at hs
    simp only [h, ← Finset.mul_sum, nsmul_eq_mul] at hs
    rw [he (m+1), he (m+2), he m] at hs
    have ha : ((shell (m+2)).card : ℝ) = 5 * ((shell (m+1)).card : ℝ) := by
      exact_mod_cast (shell_card_succ (m+1)).trans (by rw [ite_eq_right (Nat.succ_ne_zero _)])
    have hb : ((shell (m+1)).card : ℝ) =
        ((if m = 0 then 6 else 5 : ℕ) : ℝ) * ((shell m).card : ℝ) := by
      exact_mod_cast shell_card_succ m
    apply mul_left_cancel₀ (shell_card_pos (m+1)).ne'
    rw [ha, hb] at hs
    rw [hb]
    linarith only [hs]
  rw [he]
  exact mul_le_mul_of_nonneg_left (recurrence_lower ht hzero hone hr n) (shell_card_pos n).le

end BorelEquidecomposition.Angular.Free
