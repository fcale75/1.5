import ACSP.PicardDualPull
import ACSP.CurvePowerPoints
import ACSP.QuotientCurveAxes

/-! # The dual of the quotient of the elliptic power

Pull the universal family back to each elliptic axis and assemble
the resulting maps to the elliptic curve by the product property. -/
namespace ACSP.Arithmetic.HamiltonSplit.TateQuotient
open Inversion HamiltonCurve ProjectivePair CurveMap
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj Inversion.ProjectivePair.Cech
open LocalFrameMap PicardSystem
noncomputable section
open scoped Classical
variable {k J A B C D X V : Type} [Field k] [IsAlgClosed k] [CharP k 2] [DecidableEq J]
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
    [AddCommGroup X] [AddCommGroup V]
    {E Z Y L : Over (Spec (CommRingCat.of k))} [GrpObj E] [GrpObj Z] [GrpObj Y] [GrpObj L]
    [IsProper E.hom] [AlgebraicGeometry.IsIntegral E.left]
    [IsProper L.hom] [IsProper Y.hom] [IsReduced Y.left]
    {c : Multiplicative (Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ E)}
    {v : Multiplicative V ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Y)}
    {R : PicardSystem E.left C} (O : OriginClass c R)
    {P : PicardSystem Z.left A} {embed : V →+ A}
    {S : PicardProducts Z} (T : PicardProducts E)
    (p : J → (L ⟶ E)) [∀ i, IsMonHom (p i)]
    (prod : IsLimit (Fan.mk (f := fun _ : J => E) L p))
set_option maxHeartbeats 4400000

def originEmbedding : Points k →+ C := AddMonoidHom.mk' O.delta (O.add T)

omit [GrpObj Z] in
theorem dual_product (origin : closedDual c (originEmbedding O T) T R.rep)
    (dual : dualInPicard v embed S P.rep)
    (Q : PicardSystem Y.left B) (M : PicardSystem (E ⨯ Y).left D)
    (π₀ : L ⟶ Z) (d : V →+ (J → Points k))
    (restrict : ∀ i y, P.pullClass R (axis p prod i ≫ π₀).left (embed y) =
      O.delta (d y i)) :
    ∃ g : Y ⟶ L, IsMonHom g ∧
      ∀ y : V, v (.ofAdd y) ≫ g = labels c p prod (.ofAdd (d y)) := by
  have coord (i : J) := origin.pull dual Q M (axis p prod i ≫ π₀) (fun y => d y i) (restrict i)
  choose a ha using coord
  let g := Fan.IsLimit.lift prod a
  have act (y : V) : v (.ofAdd y) ≫ g = labels c p prod (.ofAdd (d y)) := by
    apply Fan.IsLimit.hom_ext prod
    intro i
    have hi : g ≫ p i = a i := Fan.IsLimit.fac prod a i
    change (_ ≫ g) ≫ p i = tuple c p prod _ ≫ p i
    rw [Category.assoc,hi,ha,coordinate]
    rfl
  exact ⟨g,SquareZero.hom_of_labels v (labels c p prod) g d act,act⟩

end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient
