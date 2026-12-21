import ACSP.PicardParameterSlices

/-! # Descent of a family of classes through an étale isogeny -/
namespace ACSP.Inversion.ProjectivePair.Cech.PicardSystem
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj LocalFrameMap OddCohomology
noncomputable section
variable {k G A B Y : Type} [Field k] [AddCommGroup G] [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup Y] {X E : Over (Spec (CommRingCat.of k))} [GrpObj X]
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
set_option maxHeartbeats 2200000
attribute [local instance] PicardProducts.c PicardProducts.a
variable (H : Poincare X) (P : PicardSystem X.left A) (Q : PicardSystem (X ⨯ X).left B)
local notation "p" => (prod.fst : X ⨯ X ⟶ X)
local notation "q" => (prod.snd : X ⨯ X ⟶ X)
local notation "incl" y => prod.lift (𝟙 X) (toBase X ≫ y)

variable [IsAlgClosed k] [IsProper X.hom] [AlgebraicGeometry.IsReduced X.left]
    (m : X ⟶ X) [IsMonHom m] [Etale m.left]

include H in
theorem Poincare.descend_slices (sur : Function.Surjective (onPoints m))
    (d : (pt ⟶ X) → A) (b : B)
    (fiber : ∀ x : pt ⟶ X, Q.pullClass P (incl x).left b = d (x ≫ m)) :
    ∃ c : B, ∀ x : pt ⟶ X, Q.pullClass P (incl x).left c = d x := by
  obtain ⟨f,h,_⟩ := H.universal P Q b
  have := H.sep
  have := H.lft
  have : Surjective m.left := proper_surjective m sur
  have : IsProper m.left := over_proper m
  have rigid : translationFibres m := by
    intro x y eq a
    rw [mul_comp,mul_comp,eq]
  have fixed (a : deckSubgroup m) : rightTranslate a.val ≫ f = f := by
    apply Rigidity.ext_on_points isOpen_univ dense_univ
    intro x _
    rw [← Category.assoc]
    apply h.same_parameter
    rw [fiber,fiber,Category.assoc,show rightTranslate a.val ≫ m = m from a.property]
  obtain ⟨g,hg⟩ := (coverTranslations m rigid).descends f.left
    (fun a => congrArg Over.Hom.left (fixed a))
  have w : g ≫ H.parameter.hom = X.hom := by
    apply (cancel_epi m.left).mp
    rw [← Category.assoc,hg,Over.w,Over.w]
  let t : X ⟶ H.parameter := Over.homMk g w
  have eq : m ≫ t = f := by ext1; exact hg
  obtain ⟨c,hc⟩ := H.bundle_class P Q t
  refine ⟨c,fun y => ?_⟩
  obtain ⟨x,hx⟩ := sur y
  change x ≫ m = y at hx
  rw [← hx,← fiber]
  obtain ⟨i⟩ := hc.point (x ≫ m)
  rw [Category.assoc x m t,eq] at i
  exact P.faithful _ _ ⟨i.symm ≪≫ (h.point x).some⟩

end
end ACSP.Inversion.ProjectivePair.Cech.PicardSystem
