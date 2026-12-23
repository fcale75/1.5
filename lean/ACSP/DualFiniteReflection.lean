import ACSP.PoincareTranspose
import ACSP.PrincipalMapIso

/-! # Detecting finiteness by transposing the Poincaré family -/
namespace ACSP.Polarization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem
open Arithmetic.HamiltonSplit TateQuotient CurveMap FiniteDegree
noncomputable section
open scoped Classical
set_option maxHeartbeats 3200000
variable {k : Type} [Field k] {X Y : Over (Spec (CommRingCat.of k))}
    [GrpObj X] [GrpObj Y] {A B : Type} [AddCommGroup A] [AddCommGroup B]
    {P : PicardSystem X.left A} {Q : PicardSystem Y.left B}
    {S : PicardProducts X} {T : PicardProducts Y}
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
attribute [local instance] DualVariety.grp DualVariety.proper DualVariety.integral
  DualVariety.groupW PicardProducts.c PicardProducts.a
variable (D : DualVariety P S) (E : DualVariety Q T)
variable [CharP k 2] [IsAlgClosed k] [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]
variable [IsProper Y.hom]

theorem DualVariety.reflect_finite {C : Type} [AddCommGroup C]
    {R : PicardSystem E.B.left C} {W : PicardProducts E.B} (F : DualVariety R W)
    (a : A) (pr : (invariants k).principal (X := X) (P.rep a))
    (f : X ⟶ Y) [IsMonHom f] (g : E.B ⟶ X) [IsMonHom g]
    (act : ∀ y : pt ⟶ E.B, P.pullClass P (rightTranslate (y ≫ g)).left a - a =
      Q.pullClass P f.left (E.cl y))
    (fin : IsFinite (F.dual D g).left) : IsFinite f.left := by
  have := PrimeProduct.commutes X 2
  obtain ⟨M,mg,⟨U⟩⟩ := LineHom.picardGroupFunctor.classes (X ⨯ E.B).left
  obtain ⟨N,ng,⟨V⟩⟩ := LineHom.picardGroupFunctor.classes (Y ⨯ E.B).left
  obtain ⟨v,hv⟩ := E.universal_class V
  let b := V.pullClass U (prod.map f (𝟙 E.B)).left v
  have rows (z : pt ⟶ E.B) : U.pullClass P (row X z).left (mixed U g P a) =
        U.pullClass P (row X z).left b := by
    unfold b
    rw [mixed_row,act,change_row U V P Q,hv]
  have := D.principal_iso a pr
  have : IsFinite (D.polar a ≫ F.dual D g).left := by
    rw [Over.comp_left]
    have : IsIso (D.polar a).left := (Over.forget _).map_isIso (D.polar a)
    infer_instance
  apply finite_from_columns V F f (D.polar a ≫ F.dual D g) v
  intro x
  have e := column_difference R U S.universal P _ _ rows x 1
  unfold b at e
  rw [mixed_difference,change_column R U V,change_column R U V,one_comp] at e
  rw [← Category.assoc,F.dual_eval,D.polar_eval]
  exact e

end
end ACSP.Polarization
