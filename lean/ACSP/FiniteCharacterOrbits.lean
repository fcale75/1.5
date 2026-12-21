import ACSP.AdelicCharacterAction
import ACSP.LocalFixed
import ACSP.AbelianCharacters

/-! # Finite orbits modulo invariant characters

The adelic group has no nontrivial continuous finite quotient. An orbit
which is finite modulo the invariant characters is therefore a singleton.
Evaluating the remaining difference at any kernel element produces an
additive homomorphism into the prime field, which must vanish too.
-/
namespace ACSP.Arithmetic
open Topology Kernel
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section
variable {E G : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [Group G] [TopologicalSpace G] (π : E →* G)
    (onto : Function.Surjective π) (op : IsOpenMap π)
    (trivial : ∀ {A : Type} [Group A] [Finite A] (f : G →* A),
      IsClosed (f.ker : Set G) → ∀ x, f x = 1)

include onto op trivial in
omit [IsTopologicalGroup E] in
private theorem trivial_lift {A : Type} [Group A] [Finite A] (μ : E →* A)
    (le : π.ker ≤ μ.ker) (cl : IsClosed (μ.ker : Set E)) (g : E) : μ g = 1 := by
  let f := π.liftOfSurjective onto ⟨μ,le⟩
  have eq (a : E) : f (π a) = μ a :=
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ ⟨μ,le⟩ _
  suffices cf : IsClosed (f.ker : Set G) from (eq g).symm.trans (trivial f cf _)
  rw [← isOpen_compl_iff]
  have e : (f.ker : Set G)ᶜ = π '' (μ.ker : Set E)ᶜ := by
    ext y
    obtain ⟨a,rfl⟩ := onto y
    constructor
    · exact fun h => ⟨a,fun m => h (MonoidHom.mem_ker.mpr
        ((eq a).trans (MonoidHom.mem_ker.mp m))),rfl⟩
    rintro ⟨b,h,hb⟩ m
    exact h (MonoidHom.mem_ker.mpr ((eq b).symm.trans (by rw [hb]; exact m)))
  rw [e]
  exact op _ cl.isOpen_compl

variable [CompactSpace π.ker] {k : Type} [Field k]

include onto op trivial in
theorem fixed_of_finite_orbit (x : X E π.ker k)
    (fin : (Set.range (fun a => onX E π.ker k a x)).Finite) (g : E) :
    onX E π.ker k g x = x := by
  let ρ := onX E π.ker k
  let S := Set.range (fun a => ρ a x)
  have : Finite S := fin
  have mem (a : E) (y : S) : ρ a y.val ∈ S := by
    obtain ⟨b,hb⟩ := y.property
    exact ⟨a*b,by change ρ (a*b) x = _; rw [map_mul,LinearEquiv.mul_apply,← hb]⟩
  let μ : E →* Equiv.Perm S := {
    toFun a := {
      toFun y := ⟨_,mem a y⟩
      invFun y := ⟨_,mem a⁻¹ y⟩
      left_inv y := Subtype.ext (show ρ a⁻¹ (ρ a y.val) = y.val by
        rw [← LinearEquiv.mul_apply,← map_mul,inv_mul_cancel,map_one]; rfl)
      right_inv y := Subtype.ext (show ρ a (ρ a⁻¹ y.val) = y.val by
        rw [← LinearEquiv.mul_apply,← map_mul,mul_inv_cancel,map_one]; rfl) }
    map_one' := Equiv.ext fun y => Subtype.ext (show ρ 1 y.val = y.val by rw [map_one]; rfl)
    map_mul' a b := Equiv.ext fun y => Subtype.ext
      (show ρ (a*b) y.val = ρ a (ρ b y.val) by rw [map_mul]; rfl) }
  have le : π.ker ≤ μ.ker := by
    intro a ha
    have h : ρ a = 1 := MonoidHom.mem_ker.mp (kernel_onX (ker_inner π) k ha)
    exact MonoidHom.mem_ker.mpr (Equiv.ext fun y =>
      Subtype.ext (show ρ a y.val = y.val by rw [h]; rfl))
  have cl : IsClosed (μ.ker : Set E) := by
    have e : (μ.ker : Set E) = ⋂ y : S, {a | ρ a y.val = y.val} := by
      ext a
      rw [Set.mem_iInter]
      exact ⟨fun h y => congrArg Subtype.val (Equiv.congr_fun (MonoidHom.mem_ker.mp h) y),
        fun h => MonoidHom.mem_ker.mpr (Equiv.ext fun y => Subtype.ext (h y))⟩
    rw [e]
    exact isClosed_iInter fun y => (smooth_X y.val).isClosed_fiber _
  have hx : x ∈ S := ⟨1,by change ρ 1 x = x; rw [map_one]; rfl⟩
  exact congrArg Subtype.val (Equiv.congr_fun (trivial_lift π onto op trivial μ le cl g) ⟨x,hx⟩)

include onto op trivial in
theorem zero_of_finite_orbit [Finite k] (x : X E π.ker k)
    (fin : (Set.range (fun a => onX E π.ker k a x)).Finite) : x = 0 := by
  obtain ⟨f,rfl⟩ := (invariants E π.ker k).mkQ_surjective x
  let ρ := onV E π.ker k
  have inv (a : E) : ρ a f - f ∈ invariants E π.ker k :=
    (Submodule.Quotient.eq _).mp (fixed_of_finite_orbit π onto op trivial _ fin a)
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  intro g
  apply Subtype.ext
  funext c
  let d : E →* Multiplicative k := MonoidHom.mk'
    (fun a => Multiplicative.ofAdd ((ρ a f).val c - f.val c)) (by
      intro a b
      have h : ρ a (ρ b f - f) = ρ b f - f := inv b a
      rw [map_sub,← LinearEquiv.mul_apply,← map_mul] at h
      have e : (ρ (a*b) f).val c - (ρ a f).val c = (ρ b f).val c - f.val c :=
        congrArg (fun u : V π.ker k => u.val c) h
      rw [← ofAdd_add,← e,add_comm,sub_add_sub_cancel])
  have le : π.ker ≤ d.ker := by
    intro a ha
    have h : ρ a = 1 := MonoidHom.mem_ker.mp (kernel_onV (ker_inner π) k ha)
    change Multiplicative.ofAdd ((ρ a f).val c - f.val c) = 1
    rw [h,show (1 : V π.ker k ≃ₗ[k] V π.ker k) f = f from rfl,sub_self]
    rfl
  have lc : IsLocallyConstant d := (smooth_V (E := E) f).comp
    (fun u => Multiplicative.ofAdd (u.val c - f.val c))
  exact sub_eq_zero.mp (Multiplicative.ofAdd.injective
    (trivial_lift π onto op trivial d le (lc.isClosed_fiber 1) g))

def FinitePrimeOrbits : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime], ∀ x : X E π.ker (ZMod ℓ),
    (Set.range (fun a => onX E π.ker (ZMod ℓ) a x)).Finite

include onto op trivial in
theorem FinitePrimeOrbits.trivial_action [IsTopologicalGroup G] [NonarchimedeanGroup π.ker]
    (perf : Dense (commutator G : Set G)) (orbits : FinitePrimeOrbits π) :
    TrivialAbAction π := by
  have van : ∀ ℓ : ℕ, ℓ.Prime → InvariantCharacters E π.ker (ZMod ℓ) := by
    intro ℓ prime f add lc a x
    have : Fact ℓ.Prime := ⟨prime⟩
    let y : V π.ker (ZMod ℓ) := ⟨f,add,lc⟩
    have z := zero_of_finite_orbit π onto op trivial _ (orbits ℓ ((invariants E π.ker (ZMod ℓ)).mkQ y))
    have h := (Submodule.Quotient.mk_eq_zero _).mp z a⁻¹
    have e := congrArg (fun u : V π.ker (ZMod ℓ) => u.val x) h
    rw [onV_apply,inv_inv] at e
    exact e
  intro a x
  rw [← div_eq_mul_inv]
  exact QuotientGroup.eq_iff_div_mem.mp (central_of_adelic π onto op perf van a x)

omit [CompactSpace π.ker] [TopologicalSpace G] in
theorem TrivialAbAction.finite_orbits (tr : TrivialAbAction π) : FinitePrimeOrbits π := by
  intro ℓ hl x
  apply (Set.finite_singleton (0 : X E π.ker (ZMod ℓ))).subset
  rintro _ ⟨a,rfl⟩
  have hx : x = 0 := by
    obtain ⟨f,rfl⟩ := (invariants E π.ker (ZMod ℓ)).mkQ_surjective x
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    intro g
    apply Subtype.ext
    funext c
    rw [onV_apply,← onAb_apply f,← onAb_apply f c]
    have eq : q π.ker (g⁻¹ • c) = q π.ker c := by
      apply QuotientGroup.eq_iff_div_mem.mpr
      rw [div_eq_mul_inv]
      exact tr _ _
    rw [eq]
  simp [hx]

omit [CompactSpace π.ker] [TopologicalSpace G] in
theorem finite_orbits_of_finite_dimension
    (h : ∀ (ℓ : ℕ) [Fact ℓ.Prime], FiniteDimensional (ZMod ℓ) (X E π.ker (ZMod ℓ))) :
    FinitePrimeOrbits π := by
  intro ℓ hp x
  have := h ℓ
  have : Finite (X E π.ker (ZMod ℓ)) := Module.finite_of_finite (ZMod ℓ)
  exact Set.toFinite _

variable {ι R : Type} [Group R] {L : LocalGroups ι}

def FiniteOrbitsAway (ρ : R →* L.H) (v : ι) : Prop :=
  letI := (L.factor v).normal
  let H := (L.factor v).incl.range
  ∃ W : OpenSubgroup L.H, IsCompact (W : Set L.H) ∧
    FinitePrimeOrbits (p ((QuotientGroup.mk' H).comp ρ) (awayLevel W H))

variable {ρ : R →* L.H} {v : ι}

theorem AbelianAway.orbits (h : AbelianAway ρ v) : FiniteOrbitsAway ρ v := by
  have := (L.factor v).normal
  obtain ⟨W,cw,hW⟩ := h
  exact ⟨W,cw,TrivialAbAction.finite_orbits _ hW⟩

theorem FiniteOrbitsAway.abelian [Group.IsPerfect R] (h : FiniteOrbitsAway ρ v)
    (dense : DenseRange ρ) (localGroups : NoFiniteImages L) : AbelianAway ρ v := by
  have := (L.factor v).normal
  have := factor_closed (L.factor v) (L.inclusion v) (L.projection v)
  obtain ⟨W,cw,fin⟩ := h
  let H := (L.factor v).incl.range
  have := away_disconnected W H cw
  let b := QuotientGroup.mk' H
  have cb : Continuous b := QuotientGroup.continuous_mk
  have onto := QuotientGroup.mk'_surjective H
  have d : DenseRange (b.comp ρ) := onto.denseRange.comp dense cb
  obtain ⟨surj,op,_⟩ := properties (b.comp ρ) (awayLevel W H) (cw.image cb) d
  have := compact_kernel (b.comp ρ) (awayLevel W H) (cw.image cb)
  have := open_basis (p (b.comp ρ) (awayLevel W H)).ker
  refine ⟨W,cw,FinitePrimeOrbits.trivial_action _ surj op ?_ (dense_commutator_of_rational d) fin⟩
  intro A _ _ f cl x
  obtain ⟨y,rfl⟩ := onto x
  exact localGroups.trivial (f.comp b) (cl.preimage cb) y

end
end ACSP.Arithmetic

