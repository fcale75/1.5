import ACSP.BundleSquareUniversal

/-! # Inversion on the square is induced by inversion on the root -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped TensorProduct
noncomputable section
variable {X : Scheme.{0}} {L M N : X.Modules} {U V W : X.Opens}
variable {s : X ⟶ X}
namespace SectionProduct
variable (P : SectionProduct L M) (h : P.IsSquare)
    (α : L ⟶ (Scheme.Modules.pushforward s).obj L)

def translated (U : X.Opens) :
    Γ(L,U) →ₗ[Γ(X,U)] Γ(L,U) →ₗ[Γ(X,U)] Γ((Scheme.Modules.pushforward s).obj M,U) where
  toFun x := {
    toFun y := P.mul (s ⁻¹ᵁ U) (α.app U x) (α.app U y)
    map_add' := by
      intro y z
      erw [map_add,map_add]
      rfl
    map_smul' := by
      intro a y
      erw [α.app_smul]
      change P.mul (s ⁻¹ᵁ U) _ (s.app U a • (show Γ(L,s ⁻¹ᵁ U) from α.app U y)) =
        s.app U a • P.mul (s ⁻¹ᵁ U) _ _
      erw [map_smul] }
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro z
    change P.mul (s ⁻¹ᵁ U) (α.app U (x+y)) (α.app U z) =
      P.mul (s ⁻¹ᵁ U) (α.app U x) (α.app U z) + P.mul (s ⁻¹ᵁ U) (α.app U y) (α.app U z)
    erw [map_add,map_add,LinearMap.add_apply]
  map_smul' := by
    intro a x
    apply LinearMap.ext
    intro z
    change P.mul (s ⁻¹ᵁ U) (α.app U (a • x)) (α.app U z) =
      s.app U a • P.mul (s ⁻¹ᵁ U) (α.app U x) (α.app U z)
    erw [α.app_smul]
    change P.mul (s ⁻¹ᵁ U) (s.app U a • (show Γ(L,s ⁻¹ᵁ U) from α.app U x)) _ = _
    erw [map_smul,LinearMap.smul_apply]

def pulled : SectionProduct L ((Scheme.Modules.pushforward s).obj M) where
  mul := P.translated α
  res := by
    intro U V a x y
    have le : s ⁻¹ᵁ V ≤ s ⁻¹ᵁ U := fun _ hv => a hv
    have nat (z : Γ(L,U)) :
        L.presheaf.map (homOfLE le).op (α.app U z) =
          α.app V (L.presheaf.map (homOfLE a).op z) :=
      (congrArg (fun m : Γ(L,U) ⟶ Γ(L,s ⁻¹ᵁ V) => m z)
        (α.mapPresheaf.naturality (homOfLE a).op)).symm
    change M.presheaf.map (homOfLE le).op
      (P.mul (s ⁻¹ᵁ U) (α.app U x) (α.app U y)) = _
    erw [P.res,nat,nat]
    rfl

def onSquare : M ⟶ (Scheme.Modules.pushforward s).obj M := P.lift (P.pulled α) h

theorem onSquare_mul (x y : Γ(L,U)) :
    (P.onSquare h α).app U (P.mul U x y) = P.mul (s ⁻¹ᵁ U) (α.app U x) (α.app U y) :=
  P.lift_mul (P.pulled α) h x y

theorem pull_mul (a : V ≤ s ⁻¹ᵁ U) (x y : Γ(L,U)) :
    pullSection (P.onSquare h α) a (P.mul U x y) =
      P.mul V (pullSection α a x) (pullSection α a y) := by
  change M.presheaf.map (homOfLE a).op ((P.onSquare h α).app U (P.mul U x y)) = _
  erw [P.onSquare_mul,P.res]
  rfl

end SectionProduct
end
end ACSP.Inversion.ProjectivePair.Cech
