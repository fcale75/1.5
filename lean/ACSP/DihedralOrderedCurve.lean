import ACSP.DihedralPrincipalSeparates

/-! # The single elliptic curve needed from Deuring's theorem

The star operation is duality relative to the origin divisor. We specify
its effect on translates of that divisor. No power of the curve or action
of a lattice is included in these data. -/
namespace ACSP.Arithmetic.Dihedral
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem
open Hermitian Hermitian.Form.UnitPair.Frame
noncomputable section
open scoped Classical
set_option maxHeartbeats 2100000
variable {k : Type} [Field k]
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
variable {O : Type} [Ring O] [StarRing O] {d : AbelianInvariants k}

structure OrderedCurve (O : Type) [Ring O] [StarRing O] (d : AbelianInvariants k) where
  E : Over (Spec (CommRingCat.of k))
  [grp : GrpObj E]
  [comm : IsCommMonObj E]
  [proper : IsProper E.hom]
  [integral : AlgebraicGeometry.IsIntegral E.left]
  [geom : GeometricallyIntegral E.hom]
  one : d.dim E = 1
  [action : Module O (Additive (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ E))]
  endo : O → (E ⟶ E)
  [hom : ∀ b, IsMonHom (endo b)]
  points : ∀ b (z : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ E),
    Additive.ofMul (z ≫ endo b) = b • Additive.ofMul z
  faith : Function.Injective endo
  full : ∀ f : E ⟶ E, IsMonHom f → ∃ b, endo b = f
  A : Type
  [group : AddCommGroup A]
  P : PicardSystem E.left A
  a : A
  s : Γ(P.rep a,⊤)
  cut : SectionDivisor.CutsOut (L := P.rep a) s (identityPoint E)
  principal : d.principal (X := E) (P.rep a)
  rosati : ∀ (b : O) (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ E),
    P.pullClass P (endo b).left (changeAt P x a) = changeAt P (x ≫ endo (star b)) a

namespace OrderedCurve
attribute [instance] grp comm proper integral geom action hom group
variable (U : OrderedCurve O d)

def power {I : Type} {X : Over (Spec (CommRingCat.of k))} [GrpObj X] [IsProper X.hom]
    [GeometricallyIntegral X.hom] (p : I → (X ⟶ U.E)) [∀ i, IsMonHom (p i)]
    (prod : IsLimit (Fan.mk (f := fun _ : I => U.E) X p)) : CurvePower k O I where
  E := U.E
  X := X
  integralX := GeometricallyIntegral.isIntegral_of_subsingleton X.hom
  p := p
  prod := prod
  endo := U.endo
  points := U.points

end OrderedCurve
end
end ACSP.Arithmetic.Dihedral
