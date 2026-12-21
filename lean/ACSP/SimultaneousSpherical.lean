import ACSP.SphericalStabilizer

/-! # A single vector spherical at every place where this is possible -/
namespace ACSP.LocalGroups
open Filter Weil Picard ClassSet ClassSet.Neighbor
noncomputable section
variable {ι k X : Type} [Field k] [CharZero k] [AddCommGroup X] [Module k X]
    {L : LocalGroups ι} {σ : L.H →* X ≃ₗ[k] X}

def integralFixed (σ : L.H →* X ≃ₗ[k] X) (v : ι) (x : X) : Prop :=
  ∀ g ∈ L.K v, σ ((L.factor v).incl g) x = x

def admitsFixed (σ : L.H →* X ≃ₗ[k] X) (v : ι) : Prop :=
  ∃ x, x ≠ 0 ∧ integralFixed σ v x

variable (sm : Smooth σ) (irr : ∀ W, Stable σ W → W ≠ ⊥ → W = ⊤)

/- In the span of the translates at v alone, the projection onto
the integral invariants is nonzero on some translate. -/
include sm irr in
theorem insert_fixed {v : ι} (sp : admitsFixed σ v) {x : X} (nx : x ≠ 0) :
    ∃ y : X, y ≠ 0 ∧ integralFixed σ v y ∧
      ∀ w, w ≠ v → integralFixed σ w x → integralFixed σ w y := by
  classical
  let i := (L.factor v).incl
  let τ := σ.comp i
  have smooth : Smooth τ := fun y => (sm y).comp_continuous (L.inclusion v)
  obtain ⟨z,nz,hz⟩ := sp
  let U := (L.K v).toSubgroup
  have cp : IsCompact (U : Set (L.G v)) := isCompact_iff_compactSpace.mpr (L.compact v)
  obtain ⟨l,nl,inv⟩ := compact_functional (σ := τ) cp smooth (x := z) hz nz
  have ex : ∃ g, l (σ g x) ≠ 0 := by
    by_contra! h
    exact nx (detects (fun e => nl (by rw [e]; rfl)) irr h)
  obtain ⟨g,hg⟩ := ex
  let a := (L.factor v).proj g
  let b := g * (i a)⁻¹
  have away : (L.factor v).proj b = 1 := by
    unfold b i
    rw [map_mul,map_inv,(L.factor v).left]
    exact mul_inv_cancel _
  let p := l.comp (σ b).toLinearMap
  let y := τ a x
  have ne : p y ≠ 0 := by
    change l (σ b (σ (i a) x)) ≠ 0
    rw [← LinearEquiv.mul_apply,← map_mul,show b * i a = g from inv_mul_cancel_right _ _]
    exact hg
  have same (u) (hu : u ∈ U) : p (τ u y) = p y := by
    change l (σ b (σ (i u) y)) = l (σ b y)
    rw [← LinearEquiv.mul_apply,← map_mul,← ((L.factor v).apart u b away).eq,
        map_mul,LinearEquiv.mul_apply]
    exact inv u hu _
  let _ : CompactSpace U := isCompact_iff_compactSpace.mp cp
  have lc : IsLocallyConstant (fun g : U => τ g.val y) :=
    (smooth y).comp_continuous continuous_subtype_val
  let S := lc.range_finite.toFinset
  have mem (t) : t ∈ S ↔ ∃ u : U, τ u.val y = t := lc.range_finite.mem_toFinset
  have ns : (S.card : k) ≠ 0 := Nat.cast_ne_zero.mpr
    (Finset.card_pos.mpr ⟨_,(mem _).mpr ⟨1,rfl⟩⟩).ne'
  refine ⟨∑ t ∈ S, t,?_,?_,?_⟩
  · have all (t) (ht : t ∈ S) : p t = p y := by
      obtain ⟨u,rfl⟩ := (mem t).mp ht
      exact same _ u.property
    intro zero
    have h := congrArg p zero
    rw [map_sum,Finset.sum_congr rfl all,Finset.sum_const,nsmul_eq_mul,map_zero] at h
    exact mul_ne_zero ns ne h
  · intro h hh
    change τ h _ = _
    rw [map_sum]
    refine Finset.sum_bij (fun t _ => τ h t) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro t ht
      obtain ⟨u,rfl⟩ := (mem t).mp ht
      exact (mem _).mpr ⟨⟨h*u.val,U.mul_mem hh u.property⟩,by rw [map_mul,LinearEquiv.mul_apply]⟩
    · exact fun _ _ _ _ e => (τ h).injective e
    intro t ht
    obtain ⟨u,rfl⟩ := (mem t).mp ht
    let w : U := ⟨h⁻¹*u.val,U.mul_mem (U.inv_mem hh) u.property⟩
    refine ⟨_,(mem _).mpr ⟨w,rfl⟩,?_⟩
    rw [← LinearEquiv.mul_apply,← map_mul,show h*w.val = u.val from mul_inv_cancel_left _ _]
  intro w hw fix h hh
  rw [map_sum]
  refine Finset.sum_congr rfl ?_
  intro t ht
  obtain ⟨u,rfl⟩ := (mem t).mp ht
  have e : τ u.val y = σ (i (u.val * a)) x := by
    change τ u.val (τ a x) = τ (u.val * a) x
    rw [map_mul,LinearEquiv.mul_apply]
  rw [e]
  rw [← LinearEquiv.mul_apply,← map_mul,((L.factor w).apart h _ (L.disjoint hw (u.val * a))).eq,
    map_mul,LinearEquiv.mul_apply,fix h hh]

include sm irr in
theorem simultaneous_fixed [Nontrivial X] :
    ∃ y : X, y ≠ 0 ∧ ∀ v, admitsFixed σ v → integralFixed σ v y := by
  classical
  obtain ⟨x,nx⟩ := exists_ne (0:X)
  have cof : ∀ᶠ v in cofinite, integralFixed σ v x :=
    L.contains_integral ((sm x).isOpen_fiber x) (by change σ 1 x = x; rw [map_one]; rfl)
  let S := (eventually_cofinite.mp cof).toFinset
  have aux (T : Finset ι) : ∃ y : X, y ≠ 0 ∧ ∀ v, admitsFixed σ v →
      (v ∈ T ∨ integralFixed σ v x) → integralFixed σ v y := by
    induction T using Finset.induction_on with
    | empty => exact ⟨x,nx,fun _ _ h => h.resolve_left (Finset.notMem_empty _)⟩
    | @insert v T _ ih =>
      obtain ⟨z,nz,fix⟩ := ih
      by_cases h : admitsFixed σ v
      · obtain ⟨y,ny,fy,old⟩ := insert_fixed sm irr h nz
        refine ⟨y,ny,fun w sp hw => ?_⟩
        by_cases e : w = v
        · exact e.symm ▸ fy
        exact old w e (fix w sp (by simpa [e] using hw))
      refine ⟨z,nz,fun w sp hw => fix w sp ?_⟩
      have e : w ≠ v := fun eq => h (eq ▸ sp)
      simpa [e] using hw
  obtain ⟨y,ny,fix⟩ := aux S
  refine ⟨y,ny,fun v h => fix v h ?_⟩
  exact or_iff_not_imp_right.mpr (fun e => (eventually_cofinite.mp cof).mem_toFinset.mpr e)

include sm irr in
theorem simultaneous_level [Nontrivial X] :
    ∃ (U : OpenSubgroup L.H) (_ : IsCompact (U : Set L.H)) (x : X), x ≠ 0 ∧
      x ∈ fixedSpace σ U.toSubgroup ∧ ∀ v, L.Full U v ↔ admitsFixed σ v := by
  obtain ⟨x,nx,fix⟩ := simultaneous_fixed sm irr
  let B : L.Box := ⟨L.K,fun w => isCompact_iff_compactSpace.mpr (L.compact w),
    Eventually.of_forall (fun _ => rfl)⟩
  let _ : MulAction L.H X := MulAction.compHom X σ
  let H : OpenSubgroup L.H := ⟨MulAction.stabilizer L.H x,(sm x).isOpen_fiber x⟩
  let U := B.level ⊓ H
  refine ⟨U,B.level_compact.of_isClosed_subset U.isClosed (fun _ h => h.1),
    x,nx,fun _ h => h.2,fun v => ⟨fun h => ⟨x,nx,fun g hg => (h.incl g hg).2⟩,?_⟩⟩
  intro sp
  refine ⟨fun _ h => h.1 v,?_⟩
  intro g hg
  refine ⟨?_,fix v sp g hg⟩
  intro w
  change (L.factor w).proj ((L.factor v).incl g) ∈ L.K w
  by_cases e : w = v
  · subst w
    rwa [(L.factor v).left]
  rw [L.disjoint e]
  exact (L.K w).one_mem

end
end ACSP.LocalGroups
