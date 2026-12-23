import ACSP.DihedralGeometricPowers
import ACSP.PrincipalTranslationFamily

/-! # A principal polarization separates the translates of its bundle -/
namespace ACSP.Arithmetic.Dihedral
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem
open Hermitian Hermitian.Form.UnitPair.Frame
noncomputable section
open scoped Classical
set_option maxHeartbeats 2100000
variable {k : Type} [Field k]
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
variable {E : Over (Spec (CommRingCat.of k))} [GrpObj E]
    [IsProper E.hom] [AlgebraicGeometry.IsIntegral E.left]
    {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (P : PicardSystem E.left A) (Q : PicardSystem (E ⨯ E).left B)
    (H : Poincare E) {d : AbelianInvariants k}
local notation "p" => (prod.fst : E ⨯ E ⟶ E)

include Q H in
theorem principal_separates (cl : principalClosed d) (a : A)
    (pr : d.principal (X := E) (P.rep a)) :
    Function.Injective fun x => P.pullClass P (rightTranslate x).left a := by
  obtain ⟨f,hf,_⟩ := H.universal P Q (translationFamily P Q a)
  have := cl E P Q H a pr f hf
  have test (x : pt ⟶ E) :
      Classifies H.bundle P Q (P.pullClass Q (p).left
        (P.pullClass P (rightTranslate x).left a - a)) ((toBase E ≫ x) ≫ f) := by
    have e : prod.map (𝟙 E) (toBase E ≫ x) =
        p ≫ prod.lift (𝟙 E) (toBase E ≫ x) := by
      apply prod.hom_ext
      · simp
      simp [← Category.assoc,comp_toBase]
    have t := hf.change_base P Q (toBase E ≫ x)
    rw [e,Over.comp_left,Q.pull_comp P Q,translation_fibre] at t
    exact t
  intro x y h
  change P.pullClass P (rightTranslate x).left a = P.pullClass P (rightTranslate y).left a at h
  have u := test x
  rw [h] at u
  have eq := (H.universal P Q _).unique u (test y)
  have id : x ≫ toBase E = 𝟙 pt := (comp_toBase x).trans (by ext1; rfl)
  have v : x ≫ f = y ≫ f := by
    simpa only [← Category.assoc,id,Category.id_comp] using congrArg (fun m => x ≫ m) eq
  apply Over.OverMorphism.ext
  exact (cancel_mono f.left).mp (congrArg Over.Hom.left v)

end
end ACSP.Arithmetic.Dihedral
