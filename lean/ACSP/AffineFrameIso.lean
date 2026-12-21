import ACSP.LineActionDescent
import ACSP.CechFactorClass

/-! # Testing an isomorphism on the affine opens trivializing a line bundle -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Module
noncomputable section
variable {X Y : Scheme.{0}} {k A : Type} [Field k] [CommRing A] [Algebra k A]
    {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of k)}
    {f : Y ⟶ X} {L M N : X.Modules} {P : Y.Modules}
    {I : Type} [Fintype I]
set_option maxHeartbeats 1300000

namespace LocalFrameMap
variable (free : locallyFreeOne L)
include free

theorem affine_frame_ext {a b : M ⟶ N}
    (eq : ∀ (V : X.Opens), IsAffineOpen V → ∀ e : Γ(L,V), FrameOn L V e →
      ∀ x : Γ(M,V), a.app V x = b.app V x) : a = b := by
  apply Scheme.Modules.hom_ext
  intro U
  ext x
  let I := {V : X.Opens // V ≤ U ∧ IsAffineOpen V ∧ ∃ e : Γ(L,V), FrameOn L V e}
  have cover : U ≤ ⨆ i : I, i.val := by
    intro y hy
    obtain ⟨V,le,fr,mem⟩ := affine_frame free U y hy
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨V,le,fr⟩,mem⟩
  let F : TopCat.Sheaf Ab X := ⟨N.presheaf,N.isSheaf⟩
  apply F.eq_of_locally_eq' (fun i : I => i.val) U
    (fun i => homOfLE i.property.1) cover _ _
  intro i
  change res N i.property.1 (a.app U x) = res N i.property.1 (b.app U x)
  rw [← naturality,← naturality]
  obtain ⟨aff,e,he⟩ := i.property.2
  exact eq _ aff e he _

theorem iso_on_frames (a : M ⟶ N)
    (bij : ∀ (V : X.Opens), IsAffineOpen V → ∀ e : Γ(L,V), FrameOn L V e →
      Function.Bijective (a.app V)) : IsIso a := by
  have : Mono a := by
    constructor
    intro T u v eq
    apply affine_frame_ext free
    intro V hv e he x
    apply (bij V hv e he).1
    exact congrArg (fun t : T ⟶ N => t.app V x) eq
  have : Epi a := by
    constructor
    intro T u v eq
    apply affine_frame_ext free
    intro V hv e he x
    obtain ⟨y,rfl⟩ := (bij V hv e he).2 x
    exact congrArg (fun t : M ⟶ T => t.app V y) eq
  exact isIso_of_mono_of_epi _

end LocalFrameMap
end
end ACSP.Inversion.ProjectivePair.Cech
