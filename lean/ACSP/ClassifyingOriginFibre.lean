import ACSP.TranslationTestTwist
import ACSP.PrincipalTranslationFamily

/-! # The translation stabilizer as a fibre of the Picard scheme -/
namespace ACSP.OriginDivisor
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Inversion.ProjectivePair Inversion.ProjectivePair.Cech LocalFrameMap
open TwoLines.FiniteKernel
noncomputable section
open scoped Classical
set_option maxHeartbeats 2800000
variable {k B : Type} [Field k] [CommRing B] [Algebra k B]

open MonObj Polarization PicardSystem
variable {C T : Over (Spec (CommRingCat.of k))} [GrpObj C] [IsCommMonObj C]
    {A G : Type} [AddCommGroup A] [AddCommGroup G]
    (H : Poincare C) (R : PicardSystem C.left A) (Q : PicardSystem (C ⨯ C).left G)
    (u : A) (j : C ⟶ H.parameter)
    (hj : Classifies H.bundle R Q (translationFamily R Q u) j)
include hj in
theorem stabilizer_fibre (x : T ⟶ C) :
    stabilizes R u x ↔ x ≫ j = (1 : T ⟶ C) ≫ j := by
  obtain ⟨D,d,⟨U⟩⟩ := LineHom.picardGroupFunctor.classes T.left
  obtain ⟨E,e,⟨V⟩⟩ := LineHom.picardGroupFunctor.classes (C ⨯ T).left
  have compare (z : T ⟶ C) :
      Classifies H.bundle U V (translationDifference R V u z) (z ≫ j) := by
    have t := difference_classifies H R Q (𝟙 C) j u (by rw [Category.id_comp]; exact hj) U V z
    rwa [Category.comp_id] at t
  have hx := compare x
  have h1 := compare 1
  rw [translationDifference,comp_one,_root_.mul_one,sub_self] at h1
  refine (base_twist R u U V x).trans ?_
  change (∃ a, translationDifference R V u x = U.pullClass V (prod.snd : C ⨯ T ⟶ T).left a) ↔ _
  constructor
  · rintro ⟨a,ha⟩
    have t := Classifies.subtract_base U V hx a
    rw [ha,sub_self] at t
    exact (H.universal U V 0).unique t h1
  intro eq
  rw [eq] at hx
  exact hx.vertical h1

end
end ACSP.OriginDivisor
