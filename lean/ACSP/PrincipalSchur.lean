import ACSP.SmoothCenter
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-! # Schur's lemma in a smooth principal series

The stabilizer of x fixes a finite-dimensional subspace. Indeed, on
the compact set in the Iwasawa decomposition, a function in this
subspace factors through the finite set of translates of x.
-/
namespace ACSP.Picard
open Weil Generation Module
noncomputable section
variable {G k V T : Type} [Group G] [Field k] [CommGroup T]
    [TopologicalSpace G] [TopologicalSpace T] [AddCommGroup V] [Module k V]
    {ρ : G →* V ≃ₗ[k] V} {U : Subgroup G} {τ : T →* G} {K : Set G}
    {x : V} (A : Induced ρ U τ K x)

def fixedByStabilizer (ρ : G →* V ≃ₗ[k] V) (x : V) : Submodule k V where
  carrier := {v | ∀ g h, ρ g x = ρ h x → ρ g v = ρ h v}
  zero_mem' := by intro g h _; simp
  add_mem' := by
    intro v w hv hw g h e
    rw [map_add,map_add,hv g h e,hw g h e]
  smul_mem' := by
    intro c v hv g h e
    rw [map_smul,map_smul,hv g h e]

include A in
theorem Induced.finite_fixed (cp : IsCompact K) (iw : Iwasawa U τ K) (sm : Smooth ρ) :
    FiniteDimensional k (fixedByStabilizer ρ x) := by
  let _ := isCompact_iff_compactSpace.mp cp
  let b := fun g : K => ρ g.val x
  have lc : IsLocallyConstant b := (sm x).comp_continuous continuous_subtype_val
  let _ := lc.range_finite.fintype
  let r := fun y : Set.range b => y.property.choose
  let f : fixedByStabilizer ρ x →ₗ[k] (Set.range b → k) :=
    LinearMap.pi (fun y => ((LinearMap.proj (r y).val).comp A.f).comp
      (fixedByStabilizer ρ x).subtype)
  apply FiniteDimensional.of_injective f
  apply (injective_iff_map_eq_zero f).mpr
  intro v zero
  apply Subtype.ext
  apply A.inj
  rw [Submodule.coe_zero,map_zero]
  funext g
  obtain ⟨u,hu,t,h,hh,rfl⟩ := iw g
  let y : Set.range b := ⟨b ⟨h,hh⟩,⟨⟨h,hh⟩,rfl⟩⟩
  have e : ρ (r y).val x = ρ h x := y.property.choose_spec
  have a : A.f v.val (r y).val = 0 := congrFun zero y
  have eq := congrArg (fun w => A.f w 1) (v.property _ _ e)
  simp only [A.equiv,one_mul] at eq
  rw [mul_assoc,A.unip _ hu,A.torus,← eq,a,mul_zero]
  rfl

include A in
theorem Induced.scalar [IsAlgClosed k] (cp : IsCompact K) (iw : Iwasawa U τ K)
    (sm : Smooth ρ) (irr : ∀ W, Stable ρ W → W ≠ ⊥ → W = ⊤)
    (D : End k V) (comm : ∀ g v, ρ g (D v) = D (ρ g v)) :
    ∃ c : k, ∀ v, D v = c • v := by
  have := A.finite_fixed cp iw sm
  let M := fixedByStabilizer ρ x
  have nx : x ≠ 0 := by
    obtain ⟨g,_,ne⟩ := A.witness
    intro e
    exact ne (congrFun ((congrArg A.f e).trans (map_zero _)) g)
  have : Nontrivial M := ⟨⟨⟨x,fun _ _ e => e⟩,0,fun eq => nx (congrArg Subtype.val eq)⟩⟩
  have st : ∀ v ∈ M, D v ∈ M := by
    intro v hv g h e
    rw [comm,comm,hv g h e]
  let d : End k M := D.restrict st
  obtain ⟨c,hc⟩ := d.exists_eigenvalue
  obtain ⟨v,hv⟩ := hc.exists_hasEigenvector
  have mem : v.val ∈ D.eigenspace c := Module.End.mem_eigenspace_iff.mpr
    (congrArg Subtype.val hv.apply_eq_smul)
  have stable : Stable ρ (D.eigenspace c) := by
    intro g w hw
    rw [Module.End.mem_eigenspace_iff,← comm,Module.End.mem_eigenspace_iff.mp hw,map_smul]
  have top := irr _ stable ((Submodule.ne_bot_iff _).mpr
    ⟨_,mem,fun eq => hv.2 (Subtype.ext eq)⟩)
  exact ⟨c,fun w => Module.End.mem_eigenspace_iff.mp (by rw [top]; trivial)⟩

include A in
theorem Induced.central_character [IsAlgClosed k] (cp : IsCompact K) (iw : Iwasawa U τ K)
    (sm : Smooth ρ) (irr : ∀ W, Stable ρ W → W ≠ ⊥ → W = ⊤)
    {Z : Type} [CommRing Z] (C : SmoothCenter G k Z) :
    ∃ χ : Z →+* k, ∀ z v, C.act ρ sm z v = χ z • v := by
  choose a ha using fun z => A.scalar cp iw sm irr (C.act ρ sm z) (C.commutes ρ sm z)
  obtain ⟨g,_,ne⟩ := A.witness
  have nx : x ≠ 0 := fun e => ne (congrFun ((congrArg A.f e).trans (map_zero _)) g)
  have inj := smul_left_injective k nx
  refine ⟨{ toFun := a
            map_zero' := inj (by dsimp only; rw [← ha,map_zero,zero_smul]; rfl)
            map_one' := inj (by dsimp only; rw [← ha,map_one,one_smul]; rfl)
            map_add' := ?_
            map_mul' := ?_ },ha⟩
  · intro u v
    apply inj
    dsimp only
    rw [← ha,map_mul,Module.End.mul_apply,ha,ha,mul_smul]
  · intro u v
    apply inj
    dsimp only
    rw [← ha,map_add,LinearMap.add_apply,ha,ha,add_smul]

end
end ACSP.Picard
