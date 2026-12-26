module

public import BorelEquidecomposition.Partial

/-! Augment a matching on a Borel family of shortest alternating paths.
Only sets in successive new layers are used. They are pairwise disjoint
on each side, so no colouring or path selection theorem is needed. -/
@[expose] public section

namespace BorelEquidecomposition.PM
open Set Function MeasureTheory
open scoped Pointwise ENNReal
variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
  [MeasurableConstSMul G X] [MeasurableEq X] {W : Finset G} {A B : Set X}
  {μ : Measure X} [SMulInvariantMeasure G X μ] (M : PM W A B)

omit [MeasurableConstSMul G X] [MeasurableEq X] in
private theorem matched {n : ℕ} {x : X} (hx : x ∈ M.U n) (hd : x ∈ M.D) :
    M.f x ∈ M.V n := (hx.resolve_left (fun h => h.2 hd)).2

omit [MeasurableEq X] in
private theorem incoming (ha : MeasurableSet A) (hb : MeasurableSet B)
    {n : ℕ} {Y : Set X} (my : MeasurableSet Y) (ys : Y ⊆ M.V (n+1)) (ny : μ Y ≠ 0) :
    ∃ w ∈ W, ∃ H : Set X, MeasurableSet H ∧ H ⊆ M.U n ∧ w • H ⊆ Y ∧ μ H ≠ 0 := by
  let H (w : G) := M.U n ∩ (w • ·) ⁻¹' Y
  have cov : Y ⊆ ⋃ w ∈ W, w • H w := by
    intro y hy
    have hv := ys hy
    rw [V_succ] at hv
    obtain ⟨w,hw,x,hx,rfl⟩ := hv.2
    exact mem_iUnion₂.mpr ⟨w,hw,mem_smul_set.mpr ⟨x,⟨hx,hy⟩,rfl⟩⟩
  by_contra! no
  apply ny
  apply measure_mono_null cov
  apply (measure_biUnion_null_iff W.countable_toSet).2
  intro w hw
  rw [measure_smul]
  refine no w hw (H w) ((M.mU ha hb n).inter (my.preimage (measurable_const_smul _)))
    inter_subset_left ?_
  rintro _ ⟨x,hx,rfl⟩
  exact hx.2

omit [MeasurableEq X] in
private theorem motion (w : G) (hw : w ∈ W) (H : Set X) :
    Equidec W H (w • H) := by
  refine ⟨(w • ·),⟨measurable_const_smul _,fun x _ => ⟨w,hw,rfl⟩⟩,?_⟩
  exact (MulAction.injective w).injOn.bijOn_image

/-- The initial edit is confined to Z. It keeps all the old images of
matched points in Z and adds the positive target set T, paying at most
one copy of the acquired measure per layer. -/
theorem reroute (ha : MeasurableSet A) (hb : MeasurableSet B) (fa : μ A ≠ ∞)
    (n : ℕ) {Y : Set X} (my : MeasurableSet Y)
    (ys : Y ⊆ M.V (n+1) \ M.V n) (ny : μ Y ≠ 0) :
    ∃ Z T : Set X, MeasurableSet Z ∧ Z ⊆ M.U n ∧ MeasurableSet T ∧ T ⊆ Y ∧
      μ T ≠ 0 ∧ μ (Z \ M.D) = μ T ∧ μ.real Z ≤ (n + 1 : ℝ) * μ.real T ∧
      Equidec W Z (M.f '' (Z ∩ M.D) ∪ T) := by
  classical
  induction n generalizing Y with
  | zero =>
    obtain ⟨w,hw,H,mh,hs,hy,hn⟩ := M.incoming ha hb my (ys.trans sdiff_subset) ny
    have h : H ⊆ A \ M.D := by simpa [U,V_zero] using hs
    have dp : Disjoint H M.D := disjoint_left.mpr fun _ hx hd => (h hx).2 hd
    refine ⟨H,w • H,mh,hs,mh.const_smul _,hy,by rwa [measure_smul],?_,?_,?_⟩
    · rw [measure_smul,show H \ M.D = H from subset_antisymm sdiff_subset (fun x hx => ⟨hx,(h hx).2⟩)]
    · simp [measureReal_def,measure_smul]
    · rw [disjoint_iff_inter_eq_empty.mp dp,image_empty,empty_union]
      exact motion w hw H
  | succ n ih =>
    obtain ⟨w,hw,H,mh,hs,hy,hn⟩ := M.incoming ha hb my (ys.trans sdiff_subset) ny
    have fresh : Disjoint (M.U n) H := by
      refine disjoint_left.mpr fun x hu hx => (ys (hy (smul_mem_smul_set hx))).2 ?_
      rw [V_succ]
      exact ⟨M.V_sub _ (ys (hy (smul_mem_smul_set hx))).1,w,hw,x,hu,rfl⟩
    have hd : H ⊆ M.D := by
      intro x hx
      exact ((hs hx).resolve_left fun h => disjoint_left.mp fresh (Or.inl h) hx).1
    have hf : M.f '' H ⊆ M.V (n+1) \ M.V n := by
      rintro _ ⟨x,hx,rfl⟩
      exact ⟨M.matched (hs hx) (hd hx),
        fun h => disjoint_left.mp fresh (Or.inr ⟨hd hx,h⟩) hx⟩
    obtain ⟨Z,T,mz,zs,mt,ts,tn,gain,cost,route⟩ :=
      ih ((M.mf.restrict hd).image mh) hf (by rwa [M.mass μ hd mh])
    let D := H ∩ M.f ⁻¹' T
    have dh : D ⊆ H := inter_subset_left
    have md : MeasurableSet D := mh.inter (mt.preimage M.mf.measurable)
    have dd := dh.trans hd
    have ft : M.f '' D = T := by
      refine subset_antisymm (image_subset_iff.mpr inter_subset_right) ?_
      intro y hy'
      obtain ⟨x,hx,rfl⟩ := ts hy'
      exact ⟨x,⟨hx,hy'⟩,rfl⟩
    have dt : μ D = μ T := (M.mass μ dd md).symm.trans (congrArg μ ft)
    have target : w • D ⊆ Y := by
      rintro _ ⟨x,hx,rfl⟩
      exact hy (smul_mem_smul_set (dh hx))
    have side : Disjoint Z D := fresh.mono zs dh
    have old : M.f '' (Z ∩ M.D) ∪ T ⊆ M.V (n+1) := by
      refine union_subset ?_ (ts.trans (hf.trans sdiff_subset))
      rintro _ ⟨x,⟨hx,hx'⟩,rfl⟩
      exact M.monoV (Nat.le_succ _) (M.matched (zs hx) hx')
    have right : Disjoint (M.f '' (Z ∩ M.D) ∪ T) (w • D) :=
      disjoint_left.mpr fun _ h h' => (ys (target h')).2 (old h)
    have z' : Z ⊆ M.U (n+1) :=
      zs.trans (union_subset_union (Subset.refl _) (inter_subset_inter (Subset.refl _)
        (preimage_mono (M.monoV (Nat.le_succ _)))))
    refine ⟨Z ∪ D,w • D,mz.union md,union_subset z' (dh.trans hs),md.const_smul _,
      target,by rwa [measure_smul,dt],?_,?_,?_⟩
    · rw [measure_smul,dt,union_sdiff_distrib,sdiff_eq_empty.mpr dd,union_empty,gain]
    · have fz := measure_ne_top_of_subset (zs.trans (M.U_sub _)) fa
      have fd := measure_ne_top_of_subset (dd.trans M.da) fa
      rw [measureReal_def,measure_union side md,ENNReal.toReal_add fz fd,dt,Nat.cast_succ,
        measureReal_def,measure_smul,dt]
      simp only [measureReal_def] at cost
      linarith
    · rw [union_inter_distrib_right,inter_eq_self_of_subset_left dd,image_union,ft]
      simpa using route.combine (motion w hw D) mz side right

/-- Splice the rerouting into the old partial matching. All alterations,
including the newly matched points, lie in the paid set Z. -/
theorem augment (ha : MeasurableSet A) (hb : MeasurableSet B) (fa : μ A ≠ ∞)
    (n : ℕ) (hp : μ ((M.V (n+1) \ M.V n) \ M.R) ≠ 0) :
    ∃ N : PM W A B, N.loss μ < M.loss μ ∧ Edit μ M N ((n + 1 : ℝ) * (M.loss μ - N.loss μ)) := by
  classical
  obtain ⟨Z,T,mz,zs,_,ts,tn,gain,cost,g,mg,bg⟩ := M.reroute ha hb fa n
    (((M.mV ha hb _).diff (M.mV ha hb _)).diff M.mR) sdiff_subset hp
  have za := zs.trans (M.U_sub _)
  let f := Z.piecewise g M.f
  have fz : EqOn g f Z := fun x hx => (piecewise_eq_of_mem _ _ _ hx).symm
  have fo : EqOn M.f f Zᶜ := fun x hx => (piecewise_eq_of_notMem _ _ _ hx).symm
  have inB : M.f '' (Z ∩ M.D) ∪ T ⊆ B :=
    union_subset ((image_mono inter_subset_right).trans M.R_sub)
      (fun y hy => M.V_sub _ (ts hy).1.1)
  have mv : Moves W (M.D ∪ Z) f := by
    refine ⟨Measurable.piecewise mz mg.measurable M.mf.measurable,?_⟩
    intro x hx
    by_cases h : x ∈ Z
    · rw [← fz h]; exact mg.motion x h
    · rw [← fo h]; exact M.mf.motion x (hx.resolve_right h)
  have maps : MapsTo f (M.D ∪ Z) B := by
    intro x hx
    by_cases h : x ∈ Z
    · rw [← fz h]; exact inB (bg.mapsTo h)
    · rw [← fo h]; exact M.fb (hx.resolve_right h)
  have sep : ∀ x ∈ Z, ∀ y ∈ M.D, y ∉ Z → f x ≠ f y := by
    intro x hx y hy hny e
    rw [← fz hx,← fo hny] at e
    rcases bg.mapsTo hx with ⟨t,ht,et⟩ | ht
    · exact hny ((M.inj ht.2 hy (et.trans e)) ▸ ht.1)
    · exact (ts ht).2 ⟨y,hy,e.symm⟩
  have inj : InjOn f (M.D ∪ Z) := by
    intro x hx y hy e
    by_cases h : x ∈ Z <;> by_cases k : y ∈ Z
    · exact (bg.congr fz).injOn h k e
    · exact (sep x h y (hy.resolve_right k) k e).elim
    · exact (sep y k x (hx.resolve_right h) h e.symm).elim
    · rw [← fo h,← fo k] at e
      exact M.inj (hx.resolve_right h) (hy.resolve_right k) e
  let N : PM W A B := ⟨M.D ∪ Z,f,M.md.union mz,union_subset M.da za,mv,maps,inj⟩
  have small : μ (Z \ M.D) ≠ ∞ := measure_ne_top_of_subset (sdiff_subset.trans za) fa
  have gain' : M.loss μ - N.loss μ = μ.real T := by
    have eq : A \ N.D = (A \ M.D) \ (Z \ M.D) := by
      change A \ (M.D ∪ Z) = _
      ext x
      simp only [mem_sdiff,mem_union]
      tauto
    unfold loss
    rw [eq,measureReal_sdiff (sdiff_subset_sdiff za (Subset.refl M.D)) (mz.diff M.md)
      (measure_ne_top_of_subset sdiff_subset fa),sub_sub_cancel,measureReal_def,gain,measureReal_def]
  have tp : 0 < μ.real T := ENNReal.toReal_pos tn (by rwa [← gain])
  exact ⟨N,sub_pos.mp (gain'.symm ▸ tp),by rw [sdiff_eq_empty.mpr
    (show M.D ⊆ N.D from subset_union_left),measure_empty],
    Z,mz,za,by rwa [gain'],fun _ h => fo h.2⟩

end BorelEquidecomposition.PM
