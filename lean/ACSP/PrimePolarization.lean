import ACSP.ReducedSquareCube
import ACSP.LineHomEvaluation
import ACSP.IsogenyRetraction
import ACSP.PrincipalTranslationFamily
import ACSP.PicardInvariantDifferences
import ACSP.ProperGroupRigidity

/-! # Principal polarizations in any positive characteristic

The theorem of the cube puts translation differences in the dual.
The dual of the identity, expressed using the given polarization,
is a section. The two varieties have the same dimension, so this
section is the inverse.
-/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits MonObj LocalFrameMap
open ACSP.Arithmetic.HamiltonSplit PicardSystem
noncomputable section
set_option maxHeartbeats 3200000
variable {k : Type} [Field k] [IsAlgClosed k] {X Y : Over (Spec (CommRingCat.of k))}
    [GrpObj X] [GrpObj Y] [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]
    [IsProper Y.hom] [AlgebraicGeometry.IsIntegral Y.left] {D : AbelianInvariants k}
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))

attribute [local instance] AbelianDual.grp AbelianDual.proper AbelianDual.integral
  AbelianDual.groupW PicardProducts.c PicardProducts.a
variable (r : ℕ) [Fact r.Prime] [CharP k r] {A : Type} [AddCommGroup A] (P : PicardSystem X.left A)
    (S : PicardProducts X)

include r

include S in
theorem PicardSystem.prime_difference_fixed (a : A) (x y : pt ⟶ X) :
    P.pullClass P (rightTranslate y).left (P.pullClass P (rightTranslate x).left a - a) =
      P.pullClass P (rightTranslate x).left a - a := by
  have : AlgebraicGeometry.IsReduced (X ⊗ X).left :=
    PrimeProduct.reduced_product r X.hom X.hom
  have e := P.translates_add S.double S.triple
    (S.universal.faces_of_reduced_square P S.double S.triple) a y x
  rw [translate_mul,Over.comp_left,P.pull_comp P P] at e
  rw [map_sub]
  exact sub_eq_sub_iff_add_eq_add.mpr (by
    rw [sub_eq_iff_eq_add.mp e]
    abel)

theorem AbelianDual.prime_embedding (law : IsogenyDegrees D)
    (L : AbelianDual D P S) (a : A) (pr : D.principal (X := X) (P.rep a))
    (j : X ⟶ S.universal.parameter)
    (hj : Classifies S.universal.bundle P S.double (translationFamily P S.double a) j) :
    IsClosedImmersion j.left := by
  obtain ⟨i,ci,hi⟩ := L.closed
  have value (x : pt ⟶ X) (w : L.W)
      (h : L.incl w = P.pullClass P (rightTranslate x).left a - a) :
      x ≫ j = L.points (.ofAdd w) ≫ i := by
    apply hj.value
    rw [translation_fibre,← h]
    exact hi w
  obtain ⟨p,hp⟩ := factor_on_points j i (by
    intro x
    obtain ⟨w,hw⟩ := (L.image _).mpr (P.prime_difference_fixed r S a x)
    exact ⟨_,value x w hw⟩)
  obtain ⟨g,hg,_,apply_g⟩ := L.dual X P a pr rfl (𝟙 X) inferInstance
  have split : g ≫ p = 𝟙 L.B := by
    apply proper_ext
    intro y
    obtain ⟨w,rfl⟩ := L.points.surjective y
    have e := apply_g w.toAdd
    rw [show Over.Hom.left (𝟙 X) = 𝟙 X.left from rfl,P.pull_id] at e
    rw [Category.comp_id,← Category.assoc]
    ext1
    apply (cancel_mono i.left).mp
    exact congrArg Over.Hom.left (show ((L.points w ≫ g) ≫ p) ≫ i = L.points w ≫ i by
      rw [Category.assoc,hp]
      exact value _ w.toAdd e)
  have : IsMonHom p := by
    apply PrimeProduct.hom_of_points r
    intro x y
    have h := Rigidity.difference p x y
    have e := congrArg (fun f => (1 : pt ⟶ L.B) ≫ f) split
    change (1 : pt ⟶ L.B) ≫ g ≫ p = (1 : pt ⟶ L.B) ≫ 𝟙 L.B at e
    rw [← Category.assoc,one_comp,Category.comp_id] at e
    rw [e,div_one] at h
    exact div_eq_iff_eq_mul.mp h
  have invp := law.retraction L.dimension.symm p g split
  have : IsIso p := ⟨⟨g,invp,split⟩⟩
  have : IsIso p.left := (Over.forget _).map_isIso p
  rw [← hp,Over.comp_left]
  infer_instance

theorem AbelianLaws.prime_principalClosed (law : AbelianLaws D) :
    ACSP.Inversion.ProjectivePair.Cech.principalClosed D := by
  intro Z _ _ _ A B _ _ R Q H a pr j hj
  obtain ⟨C,c,⟨T⟩⟩ := LineHom.picardGroupFunctor.classes (Z ⨯ Z ⨯ Z).left
  let U : PicardProducts Z := ⟨B,C,Q,T,H⟩
  obtain ⟨L⟩ := law.dual R U
  exact AbelianDual.prime_embedding r R U law.degrees L a pr j hj

end
end ACSP.Inversion.ProjectivePair.Cech

