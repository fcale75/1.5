import DoubleAction
import DoubleLine
import TranslateIndex
import ACSP.PrincipalMapIso

/-! # The quotient line for a double isogeny

All translations lift, so the quotient line belongs to the dual. Inversion
lifts as well, so this point has order dividing two. It is therefore zero
when the principally polarized variety has no nonidentity point of order two.
-/
namespace ACSP.Polarization.DoubleCover
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem FiniteDegree
noncomputable section
set_option maxHeartbeats 3200000
variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k]
    {X : Over (Spec (CommRingCat.of k))} [GrpObj X]
    [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]
    {A : Type} [AddCommGroup A] {P : PicardSystem X.left A} {S : PicardProducts X}
    (D : DualVariety P S)
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
attribute [local instance] PicardProducts.c PicardProducts.a DualVariety.grp
  DualVariety.proper DualVariety.integral DualVariety.groupW

omit [CharP k 2] [IsAlgClosed k] [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left] in
theorem translate_iso (t : pt ⟶ X) : IsIso (rightTranslate t).left := by
  have : IsIso (rightTranslate t) := by
    refine ⟨rightTranslate t⁻¹,?_,?_⟩
    · rw [← translate_mul,mul_inv_cancel,translate_one]
    · rw [← translate_mul,inv_mul_cancel,translate_one]
  exact (Over.forget _).map_isIso (rightTranslate t)

include D in
theorem trivial_quotient (h : A) (pr : (invariants k).principal (X := X) (P.rep h))
    (two : ∀ x : pt ⟶ X, x*x = 1 → x = 1)
    (f : X ⟶ X) [IsMonHom f] (d : degree f.left = 2) :
    Nonempty (quotient f.left ≅ functions X.left) := by
  obtain ⟨_,_,_,_⟩ := of_nonzero (show degree f.left ≠ 0 by omega)
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : X.left.IsSeparated := by
    rw [Scheme.isSeparated_iff,← Limits.terminal.comp_from X.hom]
    infer_instance
  obtain ⟨b,⟨i⟩⟩ := P.onto _ (line f.left fun x => (degree_eq f.left x).symm.trans d)
  have fixed (t : pt ⟶ X) : P.pullClass P (rightTranslate t).left b = b := by
    obtain ⟨x,hx⟩ := lift_proper_point f t
    have := translate_iso x
    have := translate_iso t
    refine (P.pull_iff P _ b b).mpr ⟨(Scheme.Modules.pullback _).mapIso i.symm ≪≫
      quotient_pull f.left _ (rightTranslate x).left ?_ ≪≫ i⟩
    rw [← Over.comp_left,translate_natural,hx,Over.comp_left]
  have sym : P.pullClass P (inverseMap X) b = b := by
    have : IsIso (inverseMap X) := ⟨_,inverseMap_twice X,inverseMap_twice X⟩
    refine (P.pull_iff P _ b b).mpr ⟨(Scheme.Modules.pullback _).mapIso i.symm ≪≫
      quotient_pull f.left _ (inverseMap X) ?_ ≪≫ i⟩
    rw [inverseMap,← Over.comp_left,← Over.comp_left,GrpObj.inv_comp,GrpObj.comp_inv,
      Category.comp_id,Category.id_comp]
  have neg : -b = b := (S.universal.negate P S.double b fixed).symm.trans sym
  obtain ⟨v,hv⟩ := D.of_fixed b fixed
  have := D.principal_iso h pr
  let x := v ≫ inv (D.polar h)
  have hx : x ≫ D.polar h = v := by simp [x]
  have e : x*x = 1 := by
    apply (cancel_mono (D.polar h)).mp
    rw [mul_comp,one_comp,hx]
    apply D.cl_injective
    rw [Snapper.cl_product,D.cl_one,hv]
    exact neg_eq_iff_add_eq_zero.mp neg
  rw [two x e,one_comp] at hx
  rw [← hx,D.cl_one] at hv
  subst b
  have free : locallyFreeOne (functions X.left) :=
    fun _ => ⟨⊤,trivial,_,functions_frame _⟩
  obtain ⟨c,⟨j⟩⟩ := P.onto _ free
  have hc := P.zero_of_frame (frame_iso j (functions_frame ⊤))
  subst c
  exact ⟨i ≪≫ j.symm⟩

end
end ACSP.Polarization.DoubleCover
#print axioms ACSP.Polarization.DoubleCover.trivial_quotient
