import ACSP.HamiltonCechFiber
import ACSP.FiberInitialProducts

/-! # The geometric restriction maps satisfy the shift identity for every odd level -/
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
set_option maxHeartbeats 4600000

namespace CechData

variable {P : Type} [AddCommGroup P] {inc₁ : P →+ X₀}
    {Y : Over (Spec (CommRingCat.of k))} [GrpObj Y]
    {i : Y ⟶ X} [IsMonHom i] {N : Y.left.Modules}
    {w : Y.left} {v : Y.left ⟶ Y.left} (E : Atlas Y.left v w)
    (S : SliceBundle M.points inc₁ i L N)

variable [IsProper Y.hom] [AlgebraicGeometry.IsIntegral Y.left]

theorem fiber_shift (j : OddIndex) (a : P) (ha : j.n^2 • a = 0) :
    ∃ g : ((G.levels q M).level j).T,
      ((G.levels q M).torsion j).label (.ofMul (((G.levels q M).level j).E.q g)) = inc₁ a ∧
      ∀ x, ∃ c : kˣ, ∀ z, G.fiberAt q M E S j x (((G.levels q M).level j).ρ g z) =
        c.val • G.fiberAt q M E S j (x+a) z := by
  obtain ⟨g,hg⟩ := G.lift_point M j (inc₁ a) (by rw [← map_nsmul,ha,map_zero])
  refine ⟨g,hg,fun x => ?_⟩
  obtain ⟨c,hc⟩ := S.restrict_translate G.cover E G.affine j a g hg x
  refine ⟨c,fun z => ?_⟩
  obtain ⟨b,rfl⟩ := (G.toLevel q M j).surjective z
  rw [G.lift_action]
  simp only [fiberAt,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,
    hc,map_smul]

def fibers : FiberSystem (G.levels q M) inc₁ (OddCohomology.Limit E N S.levels) where
  base := G.baseAt q M E S
  res := G.fiberAt q M E S
  pull := G.fiber_base q M E S
  shift := G.fiber_shift q M E S

end CechData

end
end ACSP.Arithmetic.HamiltonSplit

