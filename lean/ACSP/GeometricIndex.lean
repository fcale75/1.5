import ACSP.CurveEndProduct

/-! # The index calculation in the geometric endomorphism ring -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj LocalFrameMap Index
open ACSP.Arithmetic.HamiltonSplit TateQuotient CurveMap HamiltonCurve PicardSystem
open Hermitian.QuaternionModel.Hamilton
noncomputable section
open scoped Classical
variable {k C I : Type} [Field k] [CharP k 2] [AddCommGroup C] [Fintype I] [DecidableEq I]
    {E Y Z : Over (Spec (CommRingCat.of k))} [GrpObj E] [GrpObj Y]
    {u : Multiplicative (Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ E)}
    {R : PicardSystem E.left C}
set_option maxHeartbeats 3400000

def integerEnd (u : Multiplicative (Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ E))
    (I : Type) [Fintype I] [DecidableEq I] : Matrix I I ℤ →+* Matrix I I (curveEnd u) :=
  (Int.castRingHom (curveEnd u)).mapMatrix

/-- The (i,j) entry of the polarization translates along the jth factor
and restricts to the ith. No choice of a quaternion action occurs here. -/
structure GeometricIndex (O : OriginClass u R) (β : I → (E ⟶ Y))
    (Z : Over (Spec (CommRingCat.of k))) where
  Pic : Type
  [groupPic : AddCommGroup Pic]
  data : PowerRR (integerEnd u I) Pic
  index : RepresentedIndex Y Z data
  entries : ∀ a i j x, axisDifference (u := u) (R := R) index.power a (β i) (β j) x =
    O.delta ((data.polar a i j).val x)

attribute [local instance] GeometricIndex.groupPic
variable [IsAlgClosed k] [Algebra (ZMod 2) k] [Algebra.IsAlgebraic (ZMod 2) k]
    {O : OriginClass u R} {β : I → (E ⟶ Y)} (V : GeometricIndex O β Z)
    (w : Omega k) (left : O.realizes w.left.endomorphism)
    (right : O.realizes w.right.endomorphism) (rank : Module.rank ℤ (curveEnd u) ≤ 4)

def GeometricIndex.rational : EllipticIndex O w β Z where
  R := Matrix I I (curveEnd u)
  Pic := V.Pic
  incl := integerEnd u I
  data := V.data
  ρ := (curveEnd.embedding O w left right rank).mapMatrix
  inj := by
    intro a b h
    apply Matrix.ext
    intro i j
    exact curveEnd.embedding_injective O w left right rank
      (congrArg (fun M : Matrix I I Rational => M i j) h)
  compat := by
    intro A
    apply Matrix.ext
    intro i j
    simp [integerEnd,RingHom.mapMatrix_apply,Matrix.map_apply]
    norm_cast
  index := V.index
  entries := fun a i j =>
    ⟨_,V.entries a i j,curveEnd.embedding_entry O w left right rank (V.data.polar a i j)⟩

end
end ACSP.Inversion.ProjectivePair.Cech
