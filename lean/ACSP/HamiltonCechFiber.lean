import ACSP.HamiltonCechLift

/-! # Restriction on the whole level and its value on the initial subspace -/
namespace ACSP.Arithmetic.HamiltonSplit
open AlgebraicGeometry CategoryTheory Inversion Inversion.ProjectivePair
open Inversion.ProjectivePair.Cech Inversion.ProjectivePair.Cech.OddCohomology
open NumberField Hermitian Hermitian.QuaternionModel Hermitian.QuaternionModel.Hamilton
open scoped Quaternion Matrix
noncomputable section
open scoped Classical

variable {F I J k X₀ : Type} [Field F] [NumberField F] [Fintype I] [Field k] [CharP k 2]
    [AddCommGroup X₀] {W : TatePower F I k J} (q : TateQuotient W X₀)
    {X : Over (Spec (CommRingCat.of k))} [GrpObj X] {L : X.left.Modules}
    [IsCommMonObj X] [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left] [IsAlgClosed k]
    {J' A : Type} [Fintype J'] [DecidableEq I] [DecidableEq J'] [AddCommGroup A]
    {O : Subring (Matrix (I × J') (I × J') Rational)} {C : SquareClass O A}
    {ev : O →+* AddMonoid.End X₀}
    (G : CechData X L) (M : PicardModel C ev L)
set_option maxHeartbeats 1200000

namespace CechData

variable {P : Type} [AddCommGroup P] {inc₁ : P →+ X₀}
    {Y : Over (Spec (CommRingCat.of k))} [GrpObj Y]
    {i : Y ⟶ X} [IsMonHom i] {N : Y.left.Modules}
    {w : Y.left} {v : Y.left ⟶ Y.left} (E : Atlas Y.left v w)
    (S : SliceBundle M.points inc₁ i L N)

def fiberAt (j : OddIndex) (x : P) :
    ((G.levels q M).level j).space →ₗ[k] OddCohomology.Limit E N S.levels :=
  (OddCohomology.inc E N S.levels j).comp
    ((S.restrict G.cover E j x).comp (G.toLevel q M j).symm.toLinearMap)

def baseAt (x : P) :
    ((G.levels q M).level 1).space →ₗ[k] OddCohomology.Limit E N S.levels :=
  ((OddCohomology.inc E N S.levels 1).comp (fromBase E N S.levels 1)).comp
    ((S.base G.cover E x).comp (G.toInitial q M).symm.toLinearMap)

theorem fiber_base (j : OddIndex) (x : P) (z : ((G.levels q M).level 1).space) :
    G.fiberAt q M E S j x (includeOne (G.levels q M) j z) =
      G.baseAt q M E S (j.n • x) z := by
  obtain ⟨b,rfl⟩ := (G.toInitial q M).surjective z
  rw [G.include_base]
  simp only [fiberAt,baseAt,LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply,S.restrict_base,fromBase_inc]

end CechData

end
end ACSP.Arithmetic.HamiltonSplit

