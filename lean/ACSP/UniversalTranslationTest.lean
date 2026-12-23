import ACSP.FamilyTranslationDifference

/-! # Detecting the translation kernel on test schemes -/
namespace ACSP.Polarization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
variable {k : Type} [Field k] {X P T U : Over (Spec (CommRingCat.of k))}
variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

variable [GrpObj X]

/-- The translation difference is pulled back from T. Test this by comparing
its pullbacks at two points over the same map to T. For the converse take
U = T × X, v the projection and w the identity section. -/
def stabilizes (R : PicardSystem X.left A) (a : A) (x : T ⟶ X) : Prop :=
  ∀ (U : Over (Spec (CommRingCat.of k))) {C : Type} [AddCommGroup C]
    (V : PicardSystem U.left C) (u : U ⟶ T) (v w : U ⟶ X),
    R.pullClass V ((u ≫ x) * v).left a - R.pullClass V v.left a =
    R.pullClass V ((u ≫ x) * w).left a - R.pullClass V w.left a

def trivialKernel (X : Over (Spec (CommRingCat.of k))) (L : X.left.Modules) : Prop :=
  ∀ [GrpObj X] {A : Type} [AddCommGroup A] (R : PicardSystem X.left A)
    (a : A), Nonempty (L ≅ R.rep a) → ∀ {T : Over (Spec (CommRingCat.of k))}
    (x : T ⟶ X), stabilizes R a x → x = 1

theorem pull_rep {Y Z : Scheme.{0}} (R : PicardSystem Y A) (S : PicardSystem Y B)
    (V : PicardSystem Z C) (a : A) (b : B) (e : R.rep a ≅ S.rep b) (f : Z ⟶ Y) :
    R.pullClass V f a = S.pullClass V f b :=
  (R.pull_iff V f a _).mpr ⟨(Scheme.Modules.pullback f).mapIso e ≪≫ S.comparison V f b⟩

theorem change_rep (R : PicardSystem X.left A) (S : PicardSystem X.left B)
    (a : A) (b : B) (e : R.rep a ≅ S.rep b) (x : T ⟶ X)
    (h : stabilizes S b x) : stabilizes R a x := by
  intro U C cg V u v w
  simp only [pull_rep R S V a b e]
  exact h U V u v w

end
end ACSP.Polarization
