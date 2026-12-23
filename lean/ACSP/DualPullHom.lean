import ACSP.UniversalPolarMap

/-! # Pullback of translation-invariant classes defines the dual homomorphism -/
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

variable (f : X ⟶ Y) [IsMonHom f]

omit [CharP k 2] [IsAlgClosed k] [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left] in
theorem pull_translate (P : PicardSystem X.left A) (Q : PicardSystem Y.left B)
    (b : B) (x : pt ⟶ X) :
    P.pullClass P (rightTranslate x).left (Q.pullClass P f.left b) =
      Q.pullClass P f.left (Q.pullClass Q (rightTranslate (x ≫ f)).left b) := by
  rw [← Q.pull_comp P P,← Over.comp_left,translate_natural,Over.comp_left,Q.pull_comp Q P]

theorem DualVariety.dual_exists :
    ∃ (g : E.B ⟶ D.B), IsMonHom g ∧ ∀ y : pt ⟶ E.B, D.cl (y ≫ g) = Q.pullClass P f.left (E.cl y) := by
  have lift (w : E.W) : Q.pullClass P f.left (E.incl w) ∈ D.incl.range := by
    apply (D.image _).mpr
    intro x
    rw [pull_translate f P Q,(E.image _).mp ⟨w,rfl⟩]
  choose d hd using lift
  obtain ⟨G,gp,⟨U⟩⟩ := LineHom.picardGroupFunctor.classes E.B.left
  obtain ⟨V,vp,⟨R⟩⟩ := LineHom.picardGroupFunctor.classes (X ⨯ E.B).left
  obtain ⟨g,hg⟩ := closedDual.pull D.closed E.closed.inclusion U R f d (fun w => (hd w).symm)
  have acts (y : pt ⟶ E.B) : D.cl (y ≫ g) = Q.pullClass P f.left (E.cl y) := by
    obtain ⟨w,rfl⟩ := E.points.surjective y
    change D.cl (E.points (.ofAdd w.toAdd) ≫ g) = Q.pullClass P f.left (E.cl (E.points (.ofAdd w.toAdd)))
    rw [hg,D.cl_point,E.cl_point,hd]
  refine ⟨g,hom_of_origin g (D.cl_injective ?_),acts⟩
  rw [acts 1,E.cl_one,map_zero,D.cl_one]

def DualVariety.dual : E.B ⟶ D.B := (D.dual_exists E f).choose

instance DualVariety.dual_hom : IsMonHom (D.dual E f) :=
  (D.dual_exists E f).choose_spec.1

theorem DualVariety.dual_eval (y : pt ⟶ E.B) :
    D.cl (y ≫ D.dual E f) = Q.pullClass P f.left (E.cl y) :=
  (D.dual_exists E f).choose_spec.2 y

end
end ACSP.Polarization
