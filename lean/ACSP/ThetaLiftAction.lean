import ACSP.ThetaUniversalPoint
import ACSP.TestRingEndomorphisms
import ACSP.HamiltonSchemeSections

/-! # A single theta endomorphism gives compatible actions on all test rings -/
namespace ACSP.Inversion
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open ACSP.TwoLines.FiniteKernel TensorProduct
open Algebra.TensorProduct (productMap includeLeft includeRight)
noncomputable section
variable {k : Type} [Field k]
    {X Y : Over (Spec (CommRingCat.of k))} [GrpObj X] [GrpObj Y]
    (φ : X ⟶ Y) [IsMonHom φ]
namespace ThetaScheme
variable {φ} (H : ThetaScheme φ)
open KernelCoordinates
variable [IsCommMonObj X] (D : KernelCoordinates φ)
local notation "R" => D.R
local notation "R₂" => D.R ⊗[k] D.R
local notation "R₃" => D.R ⊗[k] (D.R ⊗[k] D.R)

structure LiftOver (m : X ⟶ X) where
  act : H.T ⟶ H.T
  [hom : IsMonHom act]
  fix : ∀ (A : Type) [CommRing A] [Algebra k A] a, H.scalar A a ≫ act = H.scalar A a
  over : act ≫ H.projection = H.projection ≫ m

attribute [instance] LiftOver.hom
variable {H} {m : X ⟶ X}

def LiftOver.onPoints (l : H.LiftOver m) (A : Type) [CommRing A] [Algebra k A] :
    (base k A ⟶ H.T) →* (base k A ⟶ H.T) where
  toFun x := x ≫ l.act
  map_one' := one_comp _
  map_mul' _ _ := mul_comp _ _ _

open ProjectivePair.Cech.OddCohomology
variable [CharP k 2] [IsAlgClosed k] [IsProper X.hom] [AlgebraicGeometry.IsReduced X.left]
    {O G : Type} [Ring O] [AddCommGroup G]
    {u : Multiplicative G ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)}
    {ev : O →+* AddMonoid.End G} {f : O → (X ⟶ X)}
    (real : ∀ r, realizes u ev r (f r)) {g : Oˣ}

def LiftOver.onKernel (l : H.LiftOver (f g.val)) (A : Type) [CommRing A] [Algebra k A] :
    ThetaExtension.SchemeAction D.delta (H.extension A) g where
  points := Additive (base k A ⟶ X)
  ev := testAction u ev f real A
  coord := (D.pointEquivalence A).symm
  point := (D.pointEquivalence A).toEmbedding.trans
    ⟨fun t => Additive.ofMul t.val,fun _ _ h => Subtype.ext (Additive.ofMul.injective h)⟩
  add x y := congrArg (fun t : kernelPoints φ A => Additive.ofMul t.val) (D.add_points x y)
  act := l.onPoints A
  fix := l.fix A
  over x := by
    change Additive.ofMul (D.pointEquivalence A ((D.pointEquivalence A).symm _)).val =
      Additive.ofMul ((D.pointEquivalence A ((D.pointEquivalence A).symm _)).val ≫ f g.val)
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    change Additive.ofMul ((x ≫ l.act) ≫ H.projection) =
      Additive.ofMul ((x ≫ H.projection) ≫ f g.val)
    rw [Category.assoc,Category.assoc,l.over]

end ThetaScheme
end
end ACSP.Inversion
