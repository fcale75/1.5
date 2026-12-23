import ACSP.DihedralSurfaceMatrices
import ACSP.DihedralRowData
import ACSP.DihedralFramePlane

/-! # The square of the curve and the two automorphisms used for inverse pullback -/
namespace ACSP.Arithmetic.Dihedral
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem
open Hermitian Hermitian.Form.UnitPair.Frame
noncomputable section
open scoped Classical
set_option maxHeartbeats 2100000
variable {k : Type} [Field k]
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
namespace CurveSquare
variable (E : Over (Spec (CommRingCat.of k))) [GrpObj E]
local notation "p₁" => (prod.fst : E ⨯ E ⟶ E)
local notation "p₂" => (prod.snd : E ⨯ E ⟶ E)

omit [GrpObj E] in
theorem proper [IsProper E.hom] : IsProper (E ⨯ E).hom := by
  rw [← Over.w p₁,← Over.prodLeftIsoPullback_hom_fst]
  infer_instance

omit [GrpObj E] in
theorem integral [IsProper E.hom] [GeometricallyIntegral E.hom]
    [AlgebraicGeometry.IsIntegral E.left] : AlgebraicGeometry.IsIntegral (E ⨯ E).left := by
  have : IsLocallyNoetherian E.left := LocallyOfFiniteType.isLocallyNoetherian E.hom
  exact AlgebraicGeometry.IsIntegral.of_isIso (Over.prodLeftIsoPullback E E).inv

def origin : pt ⟶ E ⨯ E := prod.lift 1 1

def reflect : E ⨯ E ⟶ E ⨯ E := prod.lift p₁ p₂⁻¹

def inverseShear : E ⨯ E ⟶ E ⨯ E := prod.lift (p₁ * p₂^2) p₂

theorem reflect_zero : origin E ≫ reflect E = origin E := by
  apply prod.hom_ext
  · rw [Category.assoc,reflect,prod.lift_fst]
  rw [Category.assoc,reflect,prod.lift_snd,GrpObj.comp_inv,origin,prod.lift_snd,inv_one]

theorem inverse_zero : origin E ≫ inverseShear E = origin E := by
  apply prod.hom_ext
  · rw [Category.assoc,inverseShear,prod.lift_fst,comp_mul,comp_pow,origin,
      prod.lift_snd,one_pow,_root_.mul_one]
  rw [Category.assoc,inverseShear,prod.lift_snd]

end CurveSquare
end
end ACSP.Arithmetic.Dihedral
