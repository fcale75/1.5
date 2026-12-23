import ACSP.DihedralGlobalDimension

/-! # The origin on a principally polarized elliptic curve -/
namespace ACSP.Arithmetic.Dihedral
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem
open Hermitian Hermitian.Form.UnitPair.Frame
noncomputable section
open scoped Classical
set_option maxHeartbeats 2100000
variable {k : Type} [Field k]
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
open FirstPull SectionDivisor ACSP.Arithmetic.HamiltonSplit.TateQuotient.CurveMap
variable {E : Over (Spec (CommRingCat.of k))} [GrpObj E] [IsCommMonObj E]
    [IsProper E.hom] [AlgebraicGeometry.IsIntegral E.left] [IsAlgClosed k]
    {D : AbelianInvariants k} (law : AbelianLaws D) (one : D.dim E = 1)
    {A : Type} [AddCommGroup A] (P : PicardSystem E.left A) {a : A}
    (principal : D.principal (X := E) (P.rep a))
    (sep : Function.Injective fun x => P.pullClass P (rightTranslate x).left a)

include law one

omit [IsAlgClosed k] in
theorem origin_not_dominant : ¬ IsDominant (identityPoint E) := by
  intro dom
  have eq : 𝟙 E = (1 : E ⟶ E) := by
    apply Over.OverMorphism.ext
    apply ext_of_isDominant_of_isSeparated E.hom
      ((Over.w (𝟙 E)).trans (Over.w (1 : E ⟶ E)).symm) (identityPoint E)
    have h : (1 : pt ⟶ E) ≫ 𝟙 E = (1 : pt ⟶ E) ≫ (1 : E ⟶ E) := by
      rw [Category.comp_id,comp_one]
    exact congrArg Over.Hom.left h
  have u := law.curve E one 1
  have v := law.curve E one 0
  rw [zpow_one,eq] at u
  rw [zpow_zero] at v
  norm_num at u v
  omega

include principal sep in
theorem principal_euler : coherentEuler E.hom (D.dim E) (P.rep a) ^ 2 = 1 := by
  obtain ⟨R⟩ := (law.index E).rr P a principal
  have id : R.polar a = 𝟙 E := by
    apply proper_ext
    intro x
    rw [Category.comp_id]
    exact sep (sub_left_inj.mp (R.translation a x).symm)
  have u := law.curve E one 1
  rw [zpow_one,one_pow] at u
  rw [R.rr,id,u]

end
end ACSP.Arithmetic.Dihedral
