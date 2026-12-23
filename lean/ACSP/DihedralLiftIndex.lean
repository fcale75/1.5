import ACSP.DihedralRestrictionSplit

/-! # A section on a divisor that does not extend forces lifting in degree one -/
namespace ACSP.Arithmetic.Dihedral
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem
open Hermitian Hermitian.Form.UnitPair.Frame
noncomputable section
open scoped Classical
set_option maxHeartbeats 2100000
variable {k : Type} [Field k]
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
open FirstPull
variable {X : Over (Spec (CommRingCat.of k))} [GrpObj X]
    {D : AbelianInvariants k} (law : AbelianIndexLaw D X)
    {C : Type} [AddCommGroup C] (Q : PicardSystem X.left C)
    {a h : C} (principal : D.principal (X := X) (Q.rep h))
    {S : ShortComplex X.left.Modules}

include principal law in
theorem lift_by_index (ex : S.ShortExact) (i : S.X₁ ≅ Q.rep a)
    (ne : coherentEuler X.hom (D.dim X) (Q.rep a) ≠ 0)
    (miss : ¬ Function.Surjective (onSections X.hom S.g ⊤)) :
    Function.Surjective (coefficient X.hom S.g) := by
  have := first_of_no_lift X.hom ex miss
  have nz := (cohomologyIso X.hom 1 i).symm.toEquiv.nontrivial
  have van := first_concentration Q law principal a ne nz 2 (by decide)
  apply onto_quotient X.hom ex
  apply (forgetGroup X.hom S.X₁ 2).subsingleton_congr.mp
  apply (cohomologyIso X.hom 2 i).toEquiv.subsingleton_congr.mpr
  exact (forgetGroup X.hom (Q.rep a) 2).subsingleton_congr.mpr van

end
end ACSP.Arithmetic.Dihedral
