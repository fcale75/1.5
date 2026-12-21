import ACSP.PicardInvariantDifferences
import ACSP.DeckMultiplicationFactor

/-! # Classifying morphisms and restrictions -/
namespace ACSP.Inversion.ProjectivePair.Cech.PicardSystem
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj LocalFrameMap OddCohomology
noncomputable section
variable {k G A B Y : Type} [Field k] [AddCommGroup G] [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup Y] {X E : Over (Spec (CommRingCat.of k))}
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
set_option maxHeartbeats 2200000
attribute [local instance] PicardProducts.c PicardProducts.a
variable (H : Poincare X) (P : PicardSystem X.left A) (Q : PicardSystem (X ⨯ X).left B)
local notation "p" => (prod.fst : X ⨯ X ⟶ X)
local notation "q" => (prod.snd : X ⨯ X ⟶ X)
local notation "incl" y => prod.lift (𝟙 X) (toBase X ≫ y)

theorem Poincare.bundle_class (f : X ⟶ H.parameter) :
    ∃ b : B, Classifies H.bundle P Q b f := by
  let j := prod.map (𝟙 X) f
  have h : locallyFreeOne ((Scheme.Modules.pullback j.left).obj H.bundle) := by
    intro y
    obtain ⟨U,h,e,t⟩ := H.line (j.left y)
    exact ⟨j.left ⁻¹ᵁ U,h,_,inverseImage_frame j.left t⟩
  obtain ⟨b,hb⟩ := Q.onto _ h
  refine ⟨b,0,?_⟩
  rw [map_zero,sub_zero]
  exact hb

variable {H P Q}
theorem Classifies.point {b : B} {f : X ⟶ H.parameter}
    (h : Classifies H.bundle P Q b f) (x : pt ⟶ X) :
    Nonempty ((Scheme.Modules.pullback (prod.lift (𝟙 X) (toBase X ≫ x ≫ f)).left).obj H.bundle ≅
      P.rep (Q.pullClass P (incl x).left b)) := by
  obtain ⟨a,⟨i⟩⟩ := h
  let j := incl x
  let m := prod.map (𝟙 X) f
  have e : j ≫ m = prod.lift (𝟙 X) (toBase X ≫ x ≫ f) := by
    apply prod.hom_ext <;> simp [j,m]
  have eq : Q.pullClass P j.left (b - P.pullClass Q (q).left a) = Q.pullClass P j.left b := by
    rw [map_sub,← P.pull_comp Q P,← Over.comp_left]
    unfold j
    rw [prod.lift_snd,P.constant P,sub_zero]
  rw [← e,Over.comp_left,show Q.pullClass P (incl x).left b = _ from eq.symm]
  exact ⟨(Scheme.Modules.pullbackComp j.left m.left).symm.app _ ≪≫
    (Scheme.Modules.pullback j.left).mapIso i ≪≫ Q.comparison P j.left _⟩

theorem Classifies.same_parameter {b : B} {f : X ⟶ H.parameter}
    (h : Classifies H.bundle P Q b f) (x y : pt ⟶ X)
    (eq : Q.pullClass P (incl x).left b = Q.pullClass P (incl y).left b) :
    x ≫ f = y ≫ f := by
  have slice (z : pt ⟶ X) : Classifies H.bundle P Q
      (P.pullClass Q (p).left (Q.pullClass P (incl z).left b)) (toBase X ≫ z ≫ f) := by
    have e : prod.map (𝟙 X) (toBase X ≫ z) = p ≫ incl z := by
      apply prod.hom_ext
      · simp
      simp [← Category.assoc,comp_toBase]
    have hz := h.change_base P Q (toBase X ≫ z)
    rw [e,Over.comp_left,Q.pull_comp P Q,Category.assoc] at hz
    exact hz
  have hx := slice x
  rw [eq] at hx
  obtain ⟨_,_,uniq⟩ := H.universal P Q (P.pullClass Q (p).left (Q.pullClass P (incl y).left b))
  have id : x ≫ toBase X = 𝟙 pt := (comp_toBase x).trans (by ext1; rfl)
  simpa only [← Category.assoc,id,Category.id_comp] using
    congrArg (fun m => x ≫ m) ((uniq _ hx).trans (uniq _ (slice y)).symm)

end
end ACSP.Inversion.ProjectivePair.Cech.PicardSystem
