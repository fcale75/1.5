import ACSP.DihedralAxisZeroScheme

/-! # The first axis is not dense when the curve has nonzero H¹ -/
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
open OddCohomology SectionDivisor FirstPull
variable [IsProper E.hom] [GeometricallyIntegral E.hom] [AlgebraicGeometry.IsIntegral E.left]

theorem axis_not_dominant (basis : k ≃ₗ[k] functionsSpace E) :
    ¬ IsDominant (xAxis E).left := by
  intro dom
  have := integral E
  have eq : p₂ = (1 : E ⨯ E ⟶ E) := by
    ext1
    apply ext_of_isDominant_of_isSeparated E.hom
      ((Over.w p₂).trans (Over.w (1 : E ⨯ E ⟶ E)).symm) (xAxis E).left
    have e : xAxis E ≫ p₂ = xAxis E ≫ (1 : E ⨯ E ⟶ E) := by
      rw [comp_one,xAxis,prod.lift_snd]
    exact congrArg Over.Hom.left e
  have e : 𝟙 E = (1 : E ⟶ E) := by
    have h := congrArg (fun f => prod.lift (1 : E ⟶ E) (𝟙 E) ≫ f) eq
    simpa only [prod.lift_snd,comp_one] using h
  have h := pre_id (basis 1)
  rw [e,pre_one] at h
  exact one_ne_zero (basis.injective (h.symm.trans (map_zero _).symm))

end CurveSquare
end
end ACSP.Arithmetic.Dihedral
