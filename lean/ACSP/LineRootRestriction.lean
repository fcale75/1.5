import ACSP.OddStableValue

/-! # Coordinate formulas for a symmetric line bundle and its translates -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory
open ACSP.Arithmetic.HamiltonSplit LocalFunctions LocalFrameMap
noncomputable section
variable {k P H : Type} [Field k] [AddCommGroup P] [AddCommGroup H]
    {X : Scheme.{0}} {p : X ⟶ Spec (CommRingCat.of k)}
    {r : P → (Spec (CommRingCat.of k) ⟶ X)}
    {E : H → X.Modules} {R : LocalFunctions k P} {a : H}
    {tr : P → (X ⟶ X)} {neg : X ⟶ X}
set_option maxHeartbeats 1600000

/-- E assigns a line bundle to each class restricted from the ambient variety.
The translation formula only concerns the root class a. -/
structure RootRestriction (E : H → X.Modules) (a : H)
    (tr : P → (X ⟶ X)) (neg : X ⟶ X) where
  free : ∀ b, locallyFreeOne (E b)
  add : ∀ b c, Nonempty (TensorPairing (E b) (E c) (E (b+c)))
  delta : P →+ H
  translate : ∀ x, Nonempty ((Scheme.Modules.pullback (tr x)).obj (E a) ≅ E (a + delta x))
  symmetric : Nonempty ((Scheme.Modules.pullback neg).obj (E a) ≅ E a)
  effective : ∃ s : Γ(E a,⊤), s ≠ 0

namespace RootRestriction
variable (D : RootRestriction E a tr neg)
    (B : PointFrames p r (E ((a+a)+(a+a)))) (g : PointFrames.Germs r R)
    (shift : ∀ x y, r y ≫ tr x = r (y+x)) (inv : ∀ x, r x ≫ neg = r (-x))

def frames (b : H) : PointFrames p r (E b) := by
  choose W mem t he using D.free b
  exact ⟨B.rat,fun x => ⟨_,mem _,t _,he _⟩,B.cover,D.free b⟩

abbrev root := (D.frames B a).coordinates
abbrev fourth := (D.root B * D.root B) * (D.root B * D.root B)

include g shift in
theorem square (x y : P) :
    R.Same (move (D.root B) x * move (D.root B) y) (move (D.root B) (x+y) * D.root B) := by
  apply PointFrames.class_square (D.frames B) g D.add a D.delta _ x y
  intro z
  exact (D.frames B a).pull_class (tr z) (fun u => u+z) (shift z) g _ (D.translate z).some

include g inv in
theorem inversion : R.Same (pullFrame (D.root B) Neg.neg) (D.root B) :=
  (D.frames B a).pull_class neg Neg.neg inv g _ D.symmetric.some

include g in
theorem fourth_class : R.Same (D.fourth B) B.coordinates :=
  PointFrames.class_fourth (D.frames B) g D.add a B

end RootRestriction
end
end ACSP.Inversion.ProjectivePair.Cech
