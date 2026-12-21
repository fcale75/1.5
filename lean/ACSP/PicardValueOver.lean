import ACSP.ClosedDual

/-! # Evaluating the classifying map of a family over an arbitrary base -/
namespace ACSP.Inversion.ProjectivePair.Cech.PicardSystem
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj LocalFrameMap
noncomputable section
variable {k A B : Type} [Field k] [AddCommGroup A] [AddCommGroup B]
    {X : Over (Spec (CommRingCat.of k))} [GrpObj X]
    {H : Poincare X} {P : PicardSystem X.left A} {Q : PicardSystem (X ⨯ X).left B}
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
local notation "p" => (prod.fst : X ⨯ X ⟶ X)
local notation "incl" y => prod.lift (𝟙 X) (toBase X ≫ y)
set_option maxHeartbeats 2200000

variable {Y : Over (Spec (CommRingCat.of k))} {C D : Type} [AddCommGroup C] [AddCommGroup D]
    {R : PicardSystem Y.left C} {S : PicardSystem (X ⨯ Y).left D}

theorem Classifies.value_over [IsAlgClosed k] [IsProper X.hom] [IsReduced X.left]
    (P : PicardSystem X.left A) (Q : PicardSystem (X ⨯ X).left B)
    {b : D} {f : Y ⟶ H.parameter} (h : Classifies H.bundle R S b f)
    (x : pt ⟶ Y) (y : pt ⟶ H.parameter)
    (matchClass : Nonempty ((Scheme.Modules.pullback (incl y).left).obj H.bundle ≅
      P.rep (S.pullClass P (incl x).left b))) : x ≫ f = y := by
  have e : prod.map (𝟙 X) (toBase X ≫ x) = p ≫ incl x := by
    apply prod.hom_ext
    · simp
    simp [← Category.assoc,comp_toBase]
  have hx := h.change_base P Q (toBase X ≫ x)
  rw [e,Over.comp_left,S.pull_comp P Q,Category.assoc] at hx
  have hy : Classifies H.bundle P Q
      (P.pullClass Q (p).left (S.pullClass P (incl x).left b)) (toBase X ≫ y) := by
    apply H.of_fibres P Q
    intro z
    have id : z ≫ toBase X = 𝟙 pt := (comp_toBase z).trans (by ext1; rfl)
    rw [← Category.assoc z,id,Category.id_comp,← P.pull_comp Q P,← Over.comp_left,
      prod.lift_fst]
    rw [show P.pullClass P (Over.Hom.left (𝟙 X)) _ = _ from P.pull_id _]
    exact matchClass
  let w : pt ⟶ X := 1
  have id : w ≫ toBase X = 𝟙 pt := (comp_toBase w).trans (by ext1; rfl)
  simpa only [← Category.assoc,id,Category.id_comp] using
    congrArg (fun m => w ≫ m) ((H.universal P Q _).unique hx hy)

end
end ACSP.Inversion.ProjectivePair.Cech.PicardSystem
