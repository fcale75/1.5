import ACSP.LineRootBundle
import ACSP.HamiltonProjectionPairing

/-! # The bundle representing a Picard class, its pullbacks, and its associated homomorphism -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory MonObj LocalFrameMap OddCohomology
noncomputable section
variable {k G H : Type} [Field k] [AddCommGroup G] [AddCommGroup H]
    {X : Over (Spec (CommRingCat.of k))} [GrpObj X]
    {u : Multiplicative G ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)}
    {E : H → X.left.Modules} {invC : H →+ H} {δ : H → (G →+ H)}
set_option maxHeartbeats 1400000

/-- Ordinary Picard group operations for the chosen representatives.
Here δ a x is the class of the translate of E a by x minus the class a. -/
structure PicardRepresentatives
    (u : Multiplicative G ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X))
    (E : H → X.left.Modules) (invC : H →+ H) (δ : H → (G →+ H)) : Prop where
  line : ∀ a, locallyFreeOne (E a)
  faithful : ∀ a b, Nonempty (E a ≅ E b) → a = b
  add : ∀ {Z : Scheme.{0}} (j : Z ⟶ X.left) (a b : H),
    Nonempty (TensorPairing ((Scheme.Modules.pullback j).obj (E a))
      ((Scheme.Modules.pullback j).obj (E b)) ((Scheme.Modules.pullback j).obj (E (a+b))))
  inverse : ∀ a, Nonempty ((Scheme.Modules.pullback (inverseMap X)).obj (E a) ≅ E (invC a))
  translate : ∀ a x, Nonempty ((Scheme.Modules.pullback (rightTranslate (u (.ofAdd x))).left).obj
    (E a) ≅ E (a + δ a x))

namespace PicardRepresentatives
variable (D : PicardRepresentatives u E invC δ) {a : H} (V : PicardValues (X := X) (E a) H)
    (values : ∀ f, Nonempty ((Scheme.Modules.pullback (Over.Hom.left (f : X ⟶ X))).obj (E a) ≅
      E (V.value f)))

include D values in
theorem respects (f h : X ⟶ X)
    (e : Nonempty ((Scheme.Modules.pullback f.left).obj (E a) ≅
      (Scheme.Modules.pullback h.left).obj (E a))) : V.value f = V.value h :=
  D.faithful _ _ ⟨(values f).some.symm ≪≫ e.some ≪≫ (values h).some⟩

include D values in
theorem stabilizer (x : G)
    (h : V.value (rightTranslate (u (.ofAdd x))) = V.value (𝟙 X)) : δ a x = 0 := by
  have e := (values (rightTranslate (u (.ofAdd x)))).some
  rw [h] at e
  have eq : a + δ a x = a := D.faithful _ _ ⟨(D.translate a x).some.symm ≪≫
    e ≪≫ (values (𝟙 X)).some.symm ≪≫ (Scheme.Modules.pullbackId X.left).app (E a)⟩
  exact add_left_cancel (eq.trans (add_zero a).symm)

include D values in
theorem tensor (f g h : X ⟶ X) (eq : V.value f + V.value g = V.value h) :
    Nonempty (TensorPairing ((Scheme.Modules.pullback f.left).obj (E a))
      ((Scheme.Modules.pullback g.left).obj (E a)) ((Scheme.Modules.pullback h.left).obj (E a))) := by
  let I := Scheme.Modules.pullbackId X.left
  obtain ⟨T⟩ := D.add (𝟙 X.left) (V.value f) (V.value g)
  rw [eq] at T
  exact ⟨T.transport ((values f).some ≪≫ (I.app _).symm)
    ((values g).some ≪≫ (I.app _).symm) (I.app _ ≪≫ (values h).some.symm)⟩

end PicardRepresentatives
end
end ACSP.Inversion.ProjectivePair.Cech
