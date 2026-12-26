module

public import BorelEquidecomposition.SpinBase
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.Module

/-!
# The spin action on the two-sphere

Conjugation by a unit quaternion restricts to a linear isometry on the
imaginary subspace. It is direct since each such action is a square.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Metric
open scoped InnerProductSpace

namespace BorelEquidecomposition.Angular

/-- Real three-space as the imaginary quaternions. -/
def pureQ (x : E) : Quaternion ℝ := ⟨0,x 0,x 1,x 2⟩

def coords (p : Quaternion ℝ) : E :=
  WithLp.toLp 2 ![p.imI,p.imJ,p.imK]

private lemma coords_pureQ (x : E) : coords (pureQ x) = x := by
  ext i
  fin_cases i <;> rfl

theorem pureQ_injective : Function.Injective pureQ :=
  Function.LeftInverse.injective coords_pureQ

@[simp] theorem pureQ_re (x : E) : (pureQ x).re = 0 := rfl

@[simp] theorem star_pureQ (x : E) : star (pureQ x) = -pureQ x :=
  Quaternion.star_eq_neg.mpr rfl

@[simp] theorem pureQ_norm (x : E) : ‖pureQ x‖ = ‖x‖ := by
  have h : ‖pureQ x‖^2 = ‖x‖^2 := by
    rw [sq ‖pureQ x‖, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def',
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [pureQ,Real.norm_eq_abs]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

@[simp] theorem pureQ_add (x y : E) : pureQ (x + y) = pureQ x + pureQ y := by
  ext <;> simp [pureQ]

@[simp] theorem pureQ_smul (t : ℝ) (x : E) : pureQ (t • x) = t • pureQ x := by
  ext <;> simp [pureQ]

def conjQ (g : K) (x : E) := coords (g.val * pureQ x * star g.val)

private lemma pureQ_conjQ (g : K) (x : E) :
    pureQ (conjQ g x) = g.val * pureQ x * star g.val := by
  have h : (g.val * pureQ x * star g.val).re = 0 := by
    apply Quaternion.star_eq_neg.mp
    rw [star_mul,star_star,star_mul,star_pureQ,neg_mul,mul_neg,mul_assoc]
  exact Quaternion.ext _ _ h.symm rfl rfl rfl

lemma conjQ_one (x : E) : conjQ 1 x = x := by
  apply pureQ_injective
  rw [pureQ_conjQ]
  change 1 * pureQ x * star (1 : Quaternion ℝ) = _
  rw [one_mul,star_one,mul_one]

lemma conjQ_mul (g h : K) (x : E) : conjQ (g*h) x = conjQ g (conjQ h x) := by
  apply pureQ_injective
  rw [pureQ_conjQ,pureQ_conjQ,pureQ_conjQ]
  change g.val * h.val * pureQ x * star (g.val * h.val) = _
  simp only [star_mul, mul_assoc]

def rotQ (g : K) : E ≃ₗᵢ[ℝ] E where
  toFun := conjQ g
  invFun := conjQ g⁻¹
  left_inv x := by rw [← conjQ_mul,inv_mul_cancel,conjQ_one]
  right_inv x := by rw [← conjQ_mul,mul_inv_cancel,conjQ_one]
  map_add' x y := by
    apply pureQ_injective
    simp only [pureQ_add,pureQ_conjQ,mul_add,add_mul]
  map_smul' t x := by
    apply pureQ_injective
    change pureQ (conjQ g (t • x)) = pureQ (t • conjQ g x)
    rw [pureQ_conjQ,pureQ_smul,pureQ_smul,pureQ_conjQ,mul_smul_comm,smul_mul_assoc]
  norm_map' x := by
    change ‖conjQ g x‖ = ‖x‖
    rw [← pureQ_norm (conjQ g x),pureQ_conjQ,norm_mul,norm_mul,Quaternion.norm_star,
      norm_K,pureQ_norm,one_mul,mul_one]

private lemma det_sq (e : E ≃ₗᵢ[ℝ] E) :
    LinearEquiv.det e.toLinearEquiv * LinearEquiv.det e.toLinearEquiv = 1 := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have h := b.det_to_matrix_orthonormalBasis_real (b.map e)
  change b.toBasis.det ((e.toLinearEquiv : E →ₗ[ℝ] E) ∘ b.toBasis) = 1 ∨
    b.toBasis.det ((e.toLinearEquiv : E →ₗ[ℝ] E) ∘ b.toBasis) = -1 at h
  rw [Module.Basis.det_comp,Module.Basis.det_self,mul_one] at h
  apply Units.ext
  rw [Units.val_mul,Units.val_one,LinearEquiv.coe_det,← sq]
  exact sq_eq_one_iff.mpr h

private lemma square_K (g : K) (hg : 1 + g.val ≠ 0) : ∃ h : K, g = h * h := by
  let p := 1 + g.val
  have hp : ‖p‖ ≠ 0 := norm_ne_zero_iff.mpr hg
  have h : ‖‖p‖⁻¹ • p‖ = 1 := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hp]
  refine ⟨⟨_,mem_sphere_zero_iff_norm.mpr h⟩,Subtype.ext ?_⟩
  change g.val = (‖p‖⁻¹ • p) * (‖p‖⁻¹ • p)
  have e : p * p = ‖p‖ • ‖p‖ • g.val := by
    have hp' : p = star p * g.val := by
      unfold p
      rw [star_add,star_one,add_mul,Quaternion.star_mul_self,normSq_K,
        Quaternion.coe_one,one_mul,add_comm]
    rw [smul_smul, ← Quaternion.normSq_eq_norm_mul_self, ← Quaternion.coe_mul_eq_smul,
      ← Quaternion.self_mul_star,mul_assoc, ← hp']
  rw [smul_mul_assoc,mul_smul_comm,e,inv_smul_smul₀ hp,inv_smul_smul₀ hp]

lemma det_rotQ (g : K) : LinearEquiv.det (rotQ g).toLinearEquiv = 1 := by
  by_cases hg : 1 + g.val = 0
  · have he : g.val = -1 := eq_neg_of_add_eq_zero_right hg
    have h : (rotQ g).toLinearEquiv = LinearEquiv.refl ℝ E := by
      apply LinearEquiv.ext
      intro x
      apply pureQ_injective
      change pureQ (conjQ g x) = pureQ x
      rw [pureQ_conjQ,he,star_neg,star_one,neg_mul,one_mul,mul_neg,mul_one,neg_neg]
    rw [h,LinearEquiv.det_refl]
  obtain ⟨u,rfl⟩ := square_K g hg
  have hu : (rotQ (u*u)).toLinearEquiv =
      (rotQ u).toLinearEquiv.trans (rotQ u).toLinearEquiv :=
    LinearEquiv.ext (fun x => conjQ_mul u u x)
  rw [hu,LinearEquiv.det_trans,det_sq]

/-- The homomorphism from unit quaternions to rotations fixing zero. -/
def spin : K →* Rot where
  toFun g := ⟨⟨(rotQ g).toAffineIsometryEquiv,det_rotQ g⟩,
    show (rotQ g) 0 = 0 from map_zero _⟩
  map_one' := Subtype.ext (Subtype.ext (AffineIsometryEquiv.ext conjQ_one))
  map_mul' g h := Subtype.ext (Subtype.ext (AffineIsometryEquiv.ext (conjQ_mul g h)))

theorem spin_apply (g : K) (x : Ω) :
    pureQ ((spin g • x : Ω) : E) = g.val * pureQ x * star g.val := by
  rw [coe_act]
  exact pureQ_conjQ g x

theorem continuous_spin : Continuous (fun p : K × Ω => spin p.1 • p.2) := by
  let l : E →ₗ[ℝ] Quaternion ℝ :=
    ⟨⟨pureQ,pureQ_add⟩,pureQ_smul⟩
  have h : Isometry pureQ := Isometry.of_dist_eq fun x y => by
    rw [dist_eq_norm,dist_eq_norm]
    change ‖l x - l y‖ = _
    rw [← map_sub]
    exact pureQ_norm _
  have he : (fun p : K × Ω => pureQ ((spin p.1 • p.2 : Ω) : E)) =
      fun p => p.1.val * pureQ p.2.val * star p.1.val := funext fun _ => spin_apply _ _
  apply continuous_induced_rng.mpr
  apply h.isEmbedding.continuous_iff.mpr
  change Continuous (fun p : K × Ω => pureQ ((spin p.1 • p.2 : Ω) : E))
  rw [he]
  exact ((continuous_subtype_val.comp continuous_fst).mul
    (h.continuous.comp (continuous_subtype_val.comp continuous_snd))).mul
    (continuous_subtype_val.comp continuous_fst).star

private lemma conjQ_plane (u : K) (x : E) (g : K) (t s : ℝ)
    (hg : g.val = t • (1 : Quaternion ℝ) + s • u.val) :
    conjQ g x = t^2 • x + (t*s) • coords (u.val * pureQ x + pureQ x * star u.val) +
      s^2 • conjQ u x := by
  have h : (u.val * pureQ x + pureQ x * star u.val).re = 0 := by
    apply Quaternion.star_eq_neg.mp
    rw [star_add,star_mul,star_mul,star_star,star_pureQ,mul_neg,neg_mul,add_comm,neg_add]
  have e : pureQ (coords (u.val * pureQ x + pureQ x * star u.val)) =
      u.val * pureQ x + pureQ x * star u.val := Quaternion.ext _ _ h.symm rfl rfl rfl
  apply pureQ_injective
  have hstar (a : ℝ) (q : Quaternion ℝ) : star (a • q) = a • star q := by
    ext <;> simp
  simp only [pureQ_add,pureQ_smul,pureQ_conjQ,hg,e,star_add,hstar,star_one,
    add_mul,mul_add,smul_mul_assoc,mul_smul_comm,one_mul,mul_one]
  module

/-- On a plane spanned by one and a unit imaginary quaternion, each
coordinate of the spin action is a quadratic in the two coefficients. -/
theorem spin_plane (u : K) (_hu : u.val.re = 0) (x : Ω) (i : Fin 3) :
    ∃ a b c : ℝ, ∀ g : K, ∀ t s : ℝ, g.val = t • (1 : Quaternion ℝ) + s • u.val →
      ((spin g • x : Ω) : E) i = a*t^2 + b*t*s + c*s^2 := by
  refine ⟨x.val i, coords (u.val * pureQ x + pureQ x * star u.val) i, conjQ u x i, ?_⟩
  intro g t s hg
  have h : (spin g • x : Ω).val = conjQ g x := by rw [coe_act]; rfl
  rw [h,conjQ_plane u x g t s hg]
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  ring

private def spinNormalize (q : Quaternion ℝ) (hq : q ≠ 0) : K :=
  ⟨‖q‖⁻¹ • q,mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hq)])⟩

private lemma spin_of_intertwine (q : Quaternion ℝ) (hq : q ≠ 0) (x y : Ω)
    (h : q * pureQ x = pureQ y * q) : spin (spinNormalize q hq) • x = y := by
  let g := spinNormalize q hq
  have e : g.val * pureQ x = pureQ y * g.val := by
    change (‖q‖⁻¹ • q) * _ = _ * (‖q‖⁻¹ • q)
    rw [smul_mul_assoc,mul_smul_comm,h]
  apply Subtype.ext
  apply pureQ_injective
  change pureQ ((spin g • x : Ω) : E) = pureQ y
  rw [spin_apply,e,mul_assoc,Quaternion.self_mul_star,normSq_K,Quaternion.coe_one,mul_one]

private lemma sq_pureQ (x : Ω) : pureQ x * pureQ x = -1 := by
  have h := Quaternion.self_mul_star (pureQ x)
  rw [star_pureQ,mul_neg,Quaternion.normSq_eq_norm_mul_self,pureQ_norm,unit,
    one_mul,Quaternion.coe_one] at h
  exact neg_eq_iff_eq_neg.mp h

private lemma antipodeQ (x : Ω) :
    ∃ q : Quaternion ℝ, q ≠ 0 ∧ q * pureQ x = -pureQ x * q := by
  let q : Quaternion ℝ := ⟨0,x.val 1,-x.val 0,0⟩
  by_cases h : q = 0
  · have hx : x.val 0 = 0 := by
      have hj := congrArg (fun q : Quaternion ℝ => q.imJ) h
      simpa [q] using hj
    refine ⟨⟨0,1,0,0⟩,fun h₀ => by
      have hi := congrArg (fun q : Quaternion ℝ => q.imI) h₀
      simp at hi, ?_⟩
    ext <;> simp [pureQ,hx]
  · refine ⟨q,h,?_⟩
    ext <;> simp [pureQ,q] <;> ring

/-- A half-turn around the sum takes one unit vector to the other, except
for antipodes, where a perpendicular axis gives the needed half-turn. -/
theorem spin_transitive (x y : Ω) : ∃ g : K, spin g • x = y := by
  by_cases h : pureQ x + pureQ y = 0
  · obtain ⟨q,hq,he⟩ := antipodeQ x
    exact ⟨_,spin_of_intertwine q hq x y (by rw [eq_neg_of_add_eq_zero_right h,he])⟩
  exact ⟨_,spin_of_intertwine _ h x y (by
    rw [add_mul,mul_add,sq_pureQ,sq_pureQ,add_comm])⟩

private lemma pureQ_anti (x y : Ω) (a : ℝ)
    (ha : ⟪(x : E), (y : E)⟫_ℝ = a) :
    pureQ x * (pureQ y - a • pureQ x) =
      -((pureQ y - a • pureQ x) * pureQ x) := by
  rw [mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,sq_pureQ,← ha,PiLp.inner_apply,Fin.sum_univ_three]
  ext <;> simp [pureQ] <;> ring

private lemma transverse_sq (X Y : Quaternion ℝ) (a : ℝ)
    (hx : X*X = -1) (hy : Y*Y = -1)
    (ha : X * (Y - a • X) = -((Y - a • X)*X)) :
    (Y - a • X) * (Y - a • X) = -1 + a • a • (1 : Quaternion ℝ) := by
  have e : (Y - a • X) * Y = Y*Y - a • (X * Y) := by rw [sub_mul,smul_mul_assoc]
  rw [mul_sub,e,hy,mul_smul_comm, ← neg_eq_iff_eq_neg.mpr ha,mul_sub,mul_smul_comm,hx]
  module

/-- The stabilizer of an axis acts transitively on each latitude circle.
Subtract the common axial component and compose two half-turns on the
perpendicular plane. The parallel and antipodal cases are included. -/
theorem spin_latitude (x y z : Ω)
    (h : ⟪(x : E), (y : E)⟫_ℝ = ⟪(x : E), (z : E)⟫_ℝ) :
    ∃ g : K, spin g • x = x ∧ spin g • y = z := by
  let a := ⟪(x : E), (z : E)⟫_ℝ
  let X := pureQ x
  let U := pureQ y - a • X
  let V := pureQ z - a • X
  have hu : X*U = -(U*X) := pureQ_anti x y a h
  have hv : X*V = -(V*X) := pureQ_anti x z a rfl
  have he : U*U = V*V := (transverse_sq _ _ _ (sq_pureQ x) (sq_pureQ y) hu).trans
    (transverse_sq _ _ _ (sq_pureQ x) (sq_pureQ z) hv).symm
  suffices key : ∃ q : Quaternion ℝ, q ≠ 0 ∧ q * X = X * q ∧ q * U = V * q by
    obtain ⟨q,hq,hx,hy⟩ := key
    refine ⟨_,spin_of_intertwine q hq x x hx,spin_of_intertwine q hq y z ?_⟩
    unfold U V at hy
    rw [mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,hx] at hy
    exact sub_left_inj.mp hy
  by_cases ha : U + V = 0
  · refine ⟨X,?_,rfl,?_⟩
    · exact norm_ne_zero_iff.mp (by rw [show X = pureQ x from rfl,pureQ_norm,unit]; norm_num)
    · rw [eq_neg_of_add_eq_zero_right ha,neg_mul,hu]
  have hn : U ≠ 0 := by
    intro h₀
    rw [h₀,zero_mul] at he
    have h₁ : V = 0 := (mul_eq_zero.mp he.symm).elim id id
    exact ha (by rw [h₀,h₁,zero_add])
  refine ⟨(U+V)*U,mul_ne_zero ha hn,?_,?_⟩
  · rw [mul_assoc,← mul_assoc X,mul_add,hu,hv,← neg_add,← add_mul,neg_mul,
      mul_assoc (U+V) X U,hu,mul_neg,neg_neg]
  · have heq : U * U * U = V * (V * U) := by rw [he,mul_assoc]
    rw [add_mul,add_mul,mul_add,heq,mul_assoc V U U,add_comm]

end BorelEquidecomposition.Angular
