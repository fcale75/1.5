import ACSP.BundleSquareAction
import ACSP.InversionOrigin

/-! # The induced involution and its affine chart at the origin -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped TensorProduct
noncomputable section
variable {X : Scheme.{0}} {L M N : X.Modules} {U V W : X.Opens}
variable {s : X ⟶ X}
namespace SectionProduct
variable (P : SectionProduct L M) (h : P.IsSquare)
    (α : L ⟶ (Scheme.Modules.pushforward s).obj L)

variable {inv : s ≫ s = 𝟙 X}

theorem twice_res (η : M ⟶ (Scheme.Modules.pushforward s).obj M)
    (inv : s ≫ s = 𝟙 X) (a : V ≤ U) (x : Γ(M,U)) :
    M.presheaf.map (homOfLE a).op (pullSection η (twiceLE inv U) (η.app U x)) =
      pullSection η (twiceLE inv V) (η.app V (M.presheaf.map (homOfLE a).op x)) := by
  have le : s ⁻¹ᵁ V ≤ s ⁻¹ᵁ U := fun _ hv => a hv
  have nat : η.app V (M.presheaf.map (homOfLE a).op x) =
      M.presheaf.map (homOfLE le).op (η.app U x) :=
    congrArg (fun m : Γ(M,U) ⟶ Γ(M,s ⁻¹ᵁ V) => m x)
      (η.mapPresheaf.naturality (homOfLE a).op)
  erw [nat,pull_res,res_pull η le (twiceLE inv V) (a.trans (twiceLE inv U))]

theorem linearized (root : Linearized α inv) : Linearized (P.onSquare h α) inv := by
  intro U z
  apply P.check_local h
  intro V a t
  obtain ⟨x,y,eq⟩ := P.pure t (M.presheaf.map (homOfLE a).op z)
  erw [twice_res _ inv a,← eq,P.onSquare_mul,P.pull_mul,root V x,root V y]

def chart (aff : IsAffineOpen U) (st : U ≤ s ⁻¹ᵁ U) (t : P.TrivialOn U) :
    LocalSquare α (P.onSquare h α) U where
  affine := aff
  stable := st
  τ := t.choose
  basis := t.choose_spec.1
  mul := P.tensor t
  equivariant := P.pull_mul h α st

variable {Λ A₀ : Type} [CommRing A₀] [SetLike Λ A₀] [AddSubgroupClass Λ A₀]
    {𝒜 : ℕ → Λ} [GradedRing 𝒜] (j : X ⟶ Proj 𝒜) [IsClosedImmersion j]

include j in
theorem at_fixed_point (inv : s ≫ s = 𝟙 X) {o : X} (fix : s o = o) :
    ∃ U : X.Opens, o ∈ U ∧ Nonempty (LocalSquare α (P.onSquare h α) U) := by
  have := separated j
  obtain ⟨V,inside,frame⟩ := h o
  obtain ⟨U,aff,mem,le,st⟩ := invariant_open j s inv inside (by rwa [fix])
  exact ⟨U,mem,⟨P.chart h α aff (fun x hx => (st x).mpr hx) (frame U le)⟩⟩

end SectionProduct
end
end ACSP.Inversion.ProjectivePair.Cech
