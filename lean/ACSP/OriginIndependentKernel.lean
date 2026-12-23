import ACSP.TranslationTestTwist

/-! # Changing the origin preserves triviality of the translation kernel -/
namespace ACSP.Polarization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
variable {k : Type} [Field k] {X P T U : Over (Spec (CommRingCat.of k))}
variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

variable [gx : GrpObj X] [IsProper X.hom] [IsAlgClosed k] [CharP k 2]
    (R : PicardSystem X.left A) (a : A)

theorem via_iso [gy : GrpObj P] [IsProper P.hom] [AlgebraicGeometry.IsIntegral P.left]
    (f : P ≅ X) (Q : PicardSystem P.left B) (b : B)
    (eq : R.pullClass Q f.hom.left a = b)
    (h : ∀ {T : Over (Spec (CommRingCat.of k))} (x : T ⟶ X), stabilizes R a x → x = 1)
    (x : T ⟶ P) (hx : stabilizes Q b x) : x = 1 := by
  subst b
  apply (cancel_mono f.hom).mp
  apply div_eq_one.mp
  apply h
  intro U C cg V u v w
  have e := hx U V u (v ≫ f.inv) (w ≫ f.inv)
  simp only [← R.pull_comp Q V,← Over.comp_left,translate,Category.assoc,
    Iso.inv_hom_id,Category.comp_id] at e
  rw [GrpObj.comp_div,← Category.assoc u (1 : T ⟶ P),comp_one]
  exact e

variable [AlgebraicGeometry.IsIntegral X.left]

theorem independent :
    trivialKernel X (R.rep a) ↔ Inversion.translationKernel (R.rep a) (𝟙 X) := by
  have : IsCommMonObj X := Inversion.PrimeProduct.commutes X 2
  rw [kernel_identity]
  constructor
  · exact fun h => h R a ⟨Iso.refl _⟩
  intro h gp B bg Q b iso T x hx
  have eq := (R.pull_iff Q (𝟙 X.left) a b).mpr
    ⟨(Scheme.Modules.pullbackId X.left).app _ ≪≫ iso.some⟩
  exact via_iso (gx := gx) (gy := gp) R a (Iso.refl X) Q b eq h x hx

end
end ACSP.Polarization
