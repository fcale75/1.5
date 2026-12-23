import ACSP.DihedralSameDivisor

/-! # Inversion commutes with pullback by a homomorphism and translation by a point of order two -/
namespace ACSP.Arithmetic.Dihedral
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem
open Hermitian Hermitian.Form.UnitPair.Frame
noncomputable section
open scoped Classical
set_option maxHeartbeats 480000
variable {k : Type} [Field k]
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
variable {E X : Over (Spec (CommRingCat.of k))} [GrpObj E] [GrpObj X]
    {A C : Type} [AddCommGroup A] [AddCommGroup C]
    (P : PicardSystem E.left A) (Q : PicardSystem X.left C)

theorem pull_inverse (f : X ⟶ E) [IsMonHom f] (a : A) :
    Q.pullClass Q (inverseMap X) (P.pullClass Q f.left a) =
    P.pullClass Q f.left (P.pullClass P (inverseMap E) a) := by
  have eq : (𝟙 X)⁻¹ ≫ f = f ≫ (𝟙 E)⁻¹ := by
    rw [GrpObj.comp_inv,Category.comp_id,GrpObj.inv_comp,Category.id_comp]
  rw [← P.pull_comp Q Q,← P.pull_comp P Q]
  have h := congrArg Over.Hom.left eq
  rw [Over.comp_left,Over.comp_left] at h
  rw [inverseMap,inverseMap,h]

variable [IsCommMonObj E]

theorem pull_two (t : pt ⟶ E) (two : t*t = 1) (a : A) :
    P.pullClass P (inverseMap E) (P.pullClass P (rightTranslate t).left a) =
    P.pullClass P (rightTranslate t).left (P.pullClass P (inverseMap E) a) := by
  have it : t⁻¹ = t := inv_eq_of_mul_eq_one_right two
  have eq : (𝟙 E)⁻¹ ≫ rightTranslate t = rightTranslate t ≫ (𝟙 E)⁻¹ := by
    rw [rightTranslate,comp_mul,Category.comp_id,← Category.assoc,comp_toBase,
      GrpObj.comp_inv,Category.comp_id,_root_.mul_inv,← GrpObj.comp_inv,it]
  rw [← P.pull_comp P P,← P.pull_comp P P]
  have h := congrArg Over.Hom.left eq
  rw [Over.comp_left,Over.comp_left] at h
  rw [inverseMap,h]

end
end ACSP.Arithmetic.Dihedral
