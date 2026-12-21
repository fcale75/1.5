import ACSP.FirstSpaceProduct
import ACSP.CechCompositeIso

/-! # Base change of an isomorphism of line bundles over an automorphism -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Scheme.Modules TensorProduct
noncomputable section
variable {k : Type} [Field k] [CharP k 2]
set_option maxHeartbeats 1000000
namespace FirstSpace
variable {D : FirstSpace k} {A : Type} [CommRing A] [Algebra k A]
open ACSP.TwoLines.FiniteKernel
namespace BaseChange
variable {V : Type} [AddCommGroup V] [Module k V]
    {j : V ≃ₗ[k] D.H1} {U : BaseChange j A}

namespace ProductData
variable (P : U.ProductData) (a : Map D D)

theorem fixed (z : A) :
    (P.upstairs a.f a.over).appTop (U.P.sections z) = U.P.sections z := by
  have e := congrArg Scheme.Hom.appTop (P.snd a.f a.over)
  rw [Scheme.Hom.comp_appTop] at e
  rw [P.compatible]
  exact congrArg (fun h => (h : Γ((base k A).left,⊤) ⟶ Γ(U.space.X,⊤)).hom
    ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom z)) e

include P in
theorem extend (i : (pullback a.f).obj D.L ≅ D.L) (hi : a.lift = alongSection i)
    [IsIso a.f] : ∃ r : U.Operator, Map.square a U.π U.π r.m ∧ IsIso r.m.lift := by
  let v := P.upstairs a.f a.over
  have e : U.π.f ≫ a.f = v ≫ U.π.f := (P.fst a.f a.over).symm
  let t := compositeIso e i P.line
  let l := compositePull D.L (rfl : v ≫ U.π.f = v ≫ U.π.f)
  let d := (pullback v).mapIso P.line.symm ≪≫ l ≪≫ t
  have agree : compositeIso rfl P.line d = t := by
    ext1
    simp [compositeIso,d,l,t]
  have over : v ≫ U.space.p = U.space.p := by
    rw [← U.π.over,← Category.assoc,← e,Category.assoc,a.over]
  let r : U.Operator := ⟨⟨v,over,alongSection d⟩,P.fixed a⟩
  refine ⟨r,⟨e,?_⟩,?_⟩
  · change a.lift ≫ (pushforward a.f).map U.π.lift ≫ (combineImages a.f e).hom.app _ =
      U.π.lift ≫ (pushforward U.π.f).map (alongSection d) ≫
        (combineImages U.π.f (rfl : v ≫ U.π.f = v ≫ U.π.f)).hom.app _
    rw [hi,P.along,composite_along,composite_along,agree]
  · have : IsIso v := P.iso a.f a.over
    exact LiftSquare.along_isIso d

end ProductData
end BaseChange
end FirstSpace
end
end ACSP.Inversion.ProjectivePair.Cech
