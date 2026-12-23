import ACSP.DihedralGeometricDimension
import ACSP.DihedralBundlePullbacks

/-! # Identifying the classes of rows on an elliptic product -/
namespace ACSP.Arithmetic.Dihedral
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem
open Hermitian Hermitian.Form.UnitPair.Frame
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000

variable {k D O C : Type} [Field k] [DivisionRing D] [StarRing D]
    [Ring O] [StarRing O] [AddCommGroup C] {incl : OrderEmbedding O D} {m : ℕ}
    {B : PicardAction incl (Fin 3 ⊕ Fin m) C} (R : EllipticRows B)
    (U : PullbackSpaces B k) (d : AbelianInvariants k)

/-- A realization of the row notation on the product. The comparison
on H¹ allows the use of small vector spaces for the representations. -/
structure ProductModel (R : EllipticRows B) (U : PullbackSpaces B k) (d : AbelianInvariants k) where
  E : Over (Spec (CommRingCat.of k))
  [grp : GrpObj E]
  [comm : IsCommMonObj E]
  [proper : IsProper E.hom]
  [integral : AlgebraicGeometry.IsIntegral E.left]
  [geom : GeometricallyIntegral E.hom]
  one : d.dim E = 1
  X : Over (Spec (CommRingCat.of k))
  [groupX : GrpObj X]
  [properX : IsProper X.hom]
  [integralX : AlgebraicGeometry.IsIntegral X.left]
  p : (Fin 3 ⊕ Fin m) → (X ⟶ E)
  [mon : ∀ i, IsMonHom (p i)]
  prod : IsLimit (Fan.mk (f := fun _ : (Fin 3 ⊕ Fin m) => E) X p)
  A : Type
  [add : AddCommGroup A]
  P : PicardSystem E.left A
  Q : PicardSystem X.left C
  S : PicardProducts E
  a : A
  principal : d.principal (X := E) (P.rep a)
  sep : Function.Injective fun x => P.pullClass P (rightTranslate x).left a
  t : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ E
  row : ((Fin 3 ⊕ Fin m) → O) →+ Additive (X ⟶ E)
  axis : ∀ i, (row (Pi.single i 1)).toMul = p i
  origin : ∀ v, R.origin v = P.pullClass Q (row v).toMul.left a
  translate : ∀ v, R.translate v =
    P.pullClass Q (row v).toMul.left (P.pullClass P (rightTranslate t).left a)
  first : ∀ b : C, U.space b ≃ₗ[k] sheafGroup X.hom (Q.rep b) 1

namespace ProductModel
attribute [instance] grp comm proper integral geom groupX properX integralX mon add
variable {R U d} (G : ProductModel R U d)

theorem bundle : R.bundle = geometricLine G.p G.P G.Q G.a G.t := by
  simp only [EllipticRows.bundle,EllipticRows.poincare,geometricLine,crossClass,
    G.origin,G.translate,map_add,toMul_add,G.axis]

include G in
theorem dimension [IsAlgClosed k] (law : AbelianLaws d) (n : ℕ) (pos : 0 < n)
    [Nontrivial (U.space (n • R.bundle))] :
    FiniteDimensional k (U.space (n • R.bundle)) ∧
      Module.finrank k (U.space (n • R.bundle)) = n ^ (3+m) :=
  compare_dimension G.p G.prod G.P G.Q G.S G.sep G.t law G.one G.principal n pos G.bundle
    (G.first _)

end ProductModel
end
end ACSP.Arithmetic.Dihedral
