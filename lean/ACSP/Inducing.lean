import ACSP.TorusQuotient
import ACSP.CyclicQuotient

/-!
# From a nonzero Jacquet module to a principal series

Use the compact set in an Iwasawa decomposition to produce finitely
many torus generators for the Jacquet module. A torus character
quotient then gives an equivariant linear functional, and the functions
g ↦ l(gv) give an injection into the induced representation.
-/
namespace ACSP.Picard
open Module Frequency Filter Topology

variable {k V G T : Type*} [Field k] [Group G] [CommGroup T] [AddCommGroup V] [Module k V]
    (ρ : G →* V ≃ₗ[k] V) (U : Subgroup G) (τ : T →* G)

abbrev differences := relations (ρ.comp U.subtype) 1

abbrev Jac := V ⧸ differences ρ U

theorem killed (u : G) (hu : u ∈ U) (x : V) :
    (differences ρ U).mkQ (ρ u x) = (differences ρ U).mkQ x := by
  apply (Submodule.Quotient.eq _).mpr
  apply Submodule.subset_span
  exact ⟨(⟨u,hu⟩,x),by simp⟩

variable (norm : ∀ t u, u ∈ U → τ t * u * (τ t)⁻¹ ∈ U)

include norm in
theorem torus_stable (t : T) :
    differences ρ U ≤ (differences ρ U).comap (ρ (τ t)).toLinearMap := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨u,x⟩,rfl⟩
  simp only [MonoidHom.comp_apply,Subgroup.subtype_apply,MonoidHom.one_apply,Units.val_one,one_smul]
  change ρ (τ t) (ρ u.val x - x) ∈ differences ρ U
  rw [map_sub]
  apply (Submodule.Quotient.eq _).mp
  have h := killed ρ U _ (norm t u.val u.property) (ρ (τ t) x)
  rw [← LinearEquiv.mul_apply,← map_mul,inv_mul_cancel_right,map_mul,LinearEquiv.mul_apply] at h
  exact h

noncomputable def torusAction : T →* Jac ρ U ≃ₗ[k] Jac ρ U := by
  let M := differences ρ U
  let a := fun t => M.mapQ M (ρ (τ t)).toLinearMap (torus_stable ρ U τ norm t)
  have one : a 1 = LinearMap.id := by
    apply LinearMap.ext
    intro x
    obtain ⟨v,rfl⟩ := M.mkQ_surjective x
    change M.mkQ (ρ (τ 1) v) = M.mkQ v
    rw [map_one,map_one]
    rfl
  have mul (t s) : (a t).comp (a s) = a (t*s) := by
    apply LinearMap.ext
    intro x
    obtain ⟨v,rfl⟩ := M.mkQ_surjective x
    change M.mkQ (ρ (τ t) (ρ (τ s) v)) = M.mkQ (ρ (τ (t*s)) v)
    rw [map_mul,map_mul,LinearEquiv.mul_apply]
  exact {
    toFun := fun t => LinearEquiv.ofLinearMap (a t) (a t⁻¹)
      (by rw [mul,mul_inv_cancel,one]) (by rw [mul,inv_mul_cancel,one])
    map_one' := LinearEquiv.ext (fun x => LinearMap.congr_fun one x)
    map_mul' := fun t s => LinearEquiv.ext (fun x => LinearMap.congr_fun (mul t s).symm x) }

theorem torus_apply (t : T) (x : V) :
    torusAction ρ U τ norm t ((differences ρ U).mkQ x) =
      (differences ρ U).mkQ (ρ (τ t) x) := rfl

variable [TopologicalSpace G] [TopologicalSpace T]

/-- Iwasawa is only needed as a factorization with compact last set. -/
def Iwasawa (U : Subgroup G) (τ : T →* G) (K : Set G) : Prop :=
  ∀ g : G, ∃ u ∈ U, ∃ t : T, ∃ h ∈ K, g = u * τ t * h

omit [TopologicalSpace T] in
theorem jacquet_generators {K : Set G} (cp : IsCompact K) (iw : Iwasawa U τ K)
    (x : V) (sm : IsLocallyConstant (fun g => ρ g x)) (full : cyclic ρ x = ⊤) :
    ∃ s : Set (Jac ρ U), s.Finite ∧
      Submodule.span k {v | ∃ t y, y ∈ s ∧ torusAction ρ U τ norm t y = v} = ⊤ := by
  let q := (differences ρ U).mkQ
  let _ := isCompact_iff_compactSpace.mp cp
  let f := fun h : K => q (ρ h.val x)
  have lc : IsLocallyConstant f := (sm.comp_continuous continuous_subtype_val).comp q
  refine ⟨Set.range f,lc.range_finite,?_⟩
  let s := {v | ∃ t y, y ∈ Set.range f ∧ torusAction ρ U τ norm t y = v}
  have le : cyclic ρ x ≤ (Submodule.span k s).comap q := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    obtain ⟨u,hu,t,h,hh,rfl⟩ := iw g
    apply Submodule.subset_span
    refine ⟨t,f ⟨h,hh⟩,⟨⟨h,hh⟩,rfl⟩,?_⟩
    change q (ρ (τ t) (ρ h x)) = q (ρ (u * τ t * h) x)
    rw [mul_assoc,map_mul,map_mul,LinearEquiv.mul_apply,LinearEquiv.mul_apply]
    exact (killed ρ U _ hu _).symm
  rw [full] at le
  apply top_unique
  intro y _
  obtain ⟨v,rfl⟩ := (differences ρ U).mkQ_surjective y
  exact le (Submodule.mem_top (x := v))

include norm in
theorem inducing [IsAlgClosed k] (ct : Continuous τ) {S : Set T}
    (cs : IsCompact S) (gen : Submonoid.closure S = ⊤)
    {K : Set G} (cp : IsCompact K) (iw : Iwasawa U τ K)
    (sm : ∀ v, IsLocallyConstant (fun g => ρ g v))
    (x : V) (full : cyclic ρ x = ⊤) (survives : Occurs (ρ.comp U.subtype) 1 x) :
    ∃ (χ : T →* kˣ) (l : V →ₗ[k] k), (∃ h ∈ K, l (ρ h x) ≠ 0) ∧
      (∀ u ∈ U, ∀ v, l (ρ u v) = l v) ∧ (∀ t v, l (ρ (τ t) v) = (χ t : k) * l v) := by
  let q := (differences ρ U).mkQ
  have : Nontrivial (Jac ρ U) := ⟨q x,0,survives⟩
  obtain ⟨s,fs,span⟩ := jacquet_generators ρ U τ norm cp iw x (sm x) full
  have lc (y : Jac ρ U) : IsLocallyConstant (fun t => torusAction ρ U τ norm t y) := by
    obtain ⟨v,rfl⟩ := (differences ρ U).mkQ_surjective y
    exact ((sm v).comp_continuous ct).comp q
  obtain ⟨χ,l,⟨y,ny⟩,eq⟩ := compact_generators _ lc S cs gen s fs span
  let p := l.comp q
  have unip (u) (h : u ∈ U) (v) : p (ρ u v) = p v := congrArg l (killed ρ U u h v)
  have torus (t v) : p (ρ (τ t) v) = (χ t : k) * p v := eq t (q v)
  refine ⟨χ,p,?_,unip,torus⟩
  by_contra! zero
  have le : cyclic ρ x ≤ p.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    obtain ⟨u,hu,t,h,hh,rfl⟩ := iw g
    change p (ρ (u * τ t * h) x) = 0
    rw [mul_assoc,map_mul,map_mul,LinearEquiv.mul_apply,
      LinearEquiv.mul_apply,unip _ hu,torus,zero _ hh,mul_zero]
  obtain ⟨v,rfl⟩ := (differences ρ U).mkQ_surjective y
  exact ny (le (show v ∈ cyclic ρ x by rw [full]; trivial))

end ACSP.Picard
