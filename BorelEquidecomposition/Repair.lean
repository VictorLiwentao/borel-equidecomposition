module

public import BorelEquidecomposition.Bernstein
public import BorelEquidecomposition.Expansion

/-! Exact Borel repair with an explicit finite list (Section 2). -/
@[expose] public section

open Set Function MeasureTheory
open scoped Pointwise

namespace BorelEquidecomposition
variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
  {A B P U Y : Set X} {W T F : Finset G} {μ : Measure X}

def Invariant (W : Finset G) (Y : Set X) : Prop :=
  ∀ w ∈ W, ∀ x : X, w • x ∈ Y ↔ x ∈ Y

def ConullMatch (μ : Measure X) (W : Finset G) (A B : Set X) : Prop :=
  ∃ A₀ B₀, A₀ ⊆ A ∧ B₀ ⊆ B ∧ MeasurableSet A₀ ∧ MeasurableSet B₀ ∧
    μ (A \ A₀) = 0 ∧ μ (B \ B₀) = 0 ∧ Equidec W A₀ B₀

/-- The finite list is fixed before the invariant null set is chosen. -/
def Absorbs (μ : Measure X) (F : Finset G) (P U : Set X) : Prop :=
  ∀ Y : Set X, MeasurableSet Y → μ Y = 0 → Invariant F Y →
    Injects F (P ∩ Y) (U ∩ Y)

omit [MeasurableSpace X] in
theorem Invariant.restrict (h : Invariant W Y) (sub : T ⊆ W) : Invariant T Y :=
  fun w hw => h w (sub hw)

variable [MeasurableConstSMul G X]

/-- The n-th layer uses words of length n. Including inverse steps
makes membership in their union invariant in both directions. -/
theorem saturate (μ : Measure X) [SMulInvariantMeasure G X μ] (W : Finset G)
    (ha : MeasurableSet A) (hn : μ A = 0) :
    ∃ Y : Set X, A ⊆ Y ∧ MeasurableSet Y ∧ μ Y = 0 ∧ Invariant W Y := by
  classical
  let V := W ∪ W⁻¹
  let L : ℕ → Set X := Nat.rec A fun _ s => motions V s
  have hl : ∀ n, MeasurableSet (L n) ∧ μ (L n) = 0 := by
    intro n
    induction n with
    | zero => exact ⟨ha,hn⟩
    | succ n ih =>
      refine ⟨measurableSet_motions V ih.1, ?_⟩
      change μ (motions V (L n)) = 0
      rw [motions_eq_biUnion]
      exact le_antisymm ((measure_biUnion_finset_le V (fun g => g • L n)).trans
        (by simp [ih.2])) bot_le
  let Z := ⋃ n, L n
  have step : ∀ g ∈ V, ∀ x ∈ Z, g • x ∈ Z := by
    intro g hg x hx
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨n+1,show g • x ∈ motions V (L n) from ⟨g,hg,x,hn,rfl⟩⟩
  refine ⟨Z,subset_iUnion L 0, MeasurableSet.iUnion fun n => (hl n).1,
    measure_iUnion_null fun n => (hl n).2,fun w hw x => ⟨?_,step w
      (Finset.mem_union_left _ hw) x⟩⟩
  intro h
  simpa using step w⁻¹ (Finset.mem_union_right _ (Finset.mem_inv.mpr ⟨w,hw,rfl⟩)) _ h

/- Restrict a matching to the complement of a saturated exceptional set. -/
omit [MeasurableConstSMul G X] in
theorem off_exception {A₀ B₀ : Set X} (ha : A₀ ⊆ A) (hb : B₀ ⊆ B)
    (da : A \ A₀ ⊆ Y) (db : B \ B₀ ⊆ Y) (hy : Invariant W Y)
    (h : Equidec W A₀ B₀) : Equidec W (A \ Y) (B \ Y) := by
  classical
  obtain ⟨f,hf,bf⟩ := h
  have sub : A \ Y ⊆ A₀ := fun x hx => by
    by_contra hn
    exact hx.2 (da ⟨hx.1,hn⟩)
  have keep : ∀ x ∈ A₀, f x ∈ Y ↔ x ∈ Y := by
    intro x hx
    obtain ⟨w,hw,e⟩ := hf.motion x hx
    rw [e, hy w hw]
  refine ⟨f,hf.restrict sub,fun x hx => ⟨hb (bf.mapsTo (sub hx)),
    fun h => hx.2 ((keep x (sub hx)).mp h)⟩,bf.injOn.mono sub,?_⟩
  intro y hy'
  have hb' : y ∈ B₀ := by
    by_contra hn
    exact hy'.2 (db ⟨hy'.1,hn⟩)
  obtain ⟨x,hx,rfl⟩ := bf.surjOn hb'
  exact ⟨x,⟨ha hx,fun h => hy'.2 ((keep x hx).mpr h)⟩,rfl⟩

variable [DecidableEq G]

theorem distribute (hU : U ⊆ P) (hcov : P ⊆ motions T B)
    (hsep : ∀ g ∈ T, ∀ t ∈ T, g ≠ t → Disjoint (g⁻¹ • U) (t⁻¹ • U))
    (hb : MeasurableSet B) (hy : Invariant T Y) :
    Injects T⁻¹ (U ∩ Y) (B ∩ Y) := by
  obtain ⟨f,hf,hs⟩ := select T⁻¹ (fun _ y => y ∈ B)
    (fun w _ => hb.preimage (measurable_const_smul w))
  have act : ∀ x ∈ U, (∃ w ∈ T⁻¹, f x = w • x) ∧ f x ∈ B := by
    intro x hx
    obtain ⟨t,ht,y,hy,rfl⟩ := hcov (hU hx)
    exact hs _ ⟨t⁻¹,Finset.mem_inv.mpr ⟨t,ht,rfl⟩,by simpa using hy⟩
  have br : ∀ x ∈ U, ∃ t ∈ T, f x = t⁻¹ • x := by
    intro x hx
    obtain ⟨w,hw,he⟩ := (act x hx).1
    obtain ⟨t,ht,rfl⟩ := Finset.mem_inv.mp hw
    exact ⟨t,ht,he⟩
  refine ⟨f,⟨hf,fun x hx => (act x hx.1).1⟩,?_,?_⟩
  · intro x hx
    obtain ⟨t,ht,he⟩ := br x hx.1
    refine ⟨(act x hx.1).2, (hy t ht (f x)).mp ?_⟩
    simpa [he] using hx.2
  · intro x hx y hy' e
    obtain ⟨s,hs,ex⟩ := br x hx.1
    obtain ⟨t,ht,ey⟩ := br y hy'.1
    by_cases eq : s = t
    · subst s
      rw [ex,ey] at e
      simpa using congrArg (fun z => t • z) e
    · exact (disjoint_left.mp (hsep s hs t ht eq)
        (show f x ∈ s⁻¹ • U from ⟨x,hx.1,ex.symm⟩)
        ⟨y,hy'.1,ey.symm.trans e.symm⟩).elim

variable [MeasurableEq X]

/-- Proposition 2.3. The new list uses just the original list and the two
directions of a single absorption followed by a covering move. -/
theorem repair [SMulInvariantMeasure G X μ]
    (ha : MeasurableSet A) (hb : MeasurableSet B) (hAP : A ⊆ P) (hBP : B ⊆ P)
    (hca : P ⊆ motions T A) (hcb : P ⊆ motions T B)
    (hU : U ⊆ P) (hsep : ∀ g ∈ T, ∀ t ∈ T, g ≠ t → Disjoint (g⁻¹ • U) (t⁻¹ • U))
    (habs : Absorbs μ F P U) (hm : ConullMatch μ W A B) :
    Equidec (W ∪ (T⁻¹ * F ∪ (T⁻¹ * F)⁻¹)) A B := by
  obtain ⟨A₀,B₀,ha₀,hb₀,ma,mb,na,nb,match₀⟩ := hm
  obtain ⟨Z,sub,mz,nz,iz⟩ := saturate μ (W ∪ (T ∪ F))
    ((ha.diff ma).union (hb.diff mb)) (measure_union_null na nb)
  have it : Invariant T Z := iz.restrict (Finset.subset_union_left.trans Finset.subset_union_right)
  have iF : Invariant F Z := iz.restrict (Finset.subset_union_right.trans Finset.subset_union_right)
  have out := off_exception ha₀ hb₀ (subset_union_left.trans sub)
    (subset_union_right.trans sub) (iz.restrict Finset.subset_union_left) match₀
  obtain ⟨f,hf,mf,inj⟩ := habs Z mz nz iF
  have toU : ∀ D ⊆ P, Injects F (D ∩ Z) (U ∩ Z) := by
    intro D h
    have h' : D ∩ Z ⊆ P ∩ Z := fun _ hx => ⟨h hx.1,hx.2⟩
    exact ⟨f,hf.restrict h',mf.mono_left h',inj.mono h'⟩
  have forward := (distribute hU hcb hsep hb it).comp (toU A hAP)
  have backward := (distribute hU hca hsep ha it).comp (toU B hBP)
  have inside := schroederBernstein (ha.inter mz) (hb.inter mz) forward backward
  have r := out.combine inside (ha.diff mz)
    (disjoint_left.mpr fun _ h k => h.2 k.2) (disjoint_left.mpr fun _ h k => h.2 k.2)
  have split : ∀ D : Set X, D \ Z ∪ D ∩ Z = D := by
    intro D
    ext x
    simp only [mem_union,mem_sdiff,mem_inter_iff]
    tauto
  rwa [split,split] at r

end BorelEquidecomposition
