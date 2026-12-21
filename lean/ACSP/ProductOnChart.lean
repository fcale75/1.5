import ACSP.GeometricFiberTest
import ACSP.LocalProductValue

/-! # Evaluating pulled back products along the complementary fibers

The map f to the first factor includes multiplication by the level n.
On the chart where the second factor is trivialized we identify the
bundle with the inverse image of the first line bundle. -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory
noncomputable section
variable {X Y : Scheme.{0}} {L : Y.Modules} {M : X.Modules} {U V : Y.Opens}

variable {o : X} {s : X ⟶ X} {k : Type} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {D : Atlas X s o}
    (B : BasisAtZero p M D)

open LocalFrameMap
variable {π : Y ⟶ X} {A H : Type} [AddCommGroup A] [AddCommGroup H] [Module k H]

structure ProductOnChart (B : BasisAtZero p M D) (a : A → FiberInclusion π L M)
    (v : A → H →ₗ[k] k) (n : ℕ)
    (prod : H →ₗ[k] term p ((Scheme.Modules.pushforward π).obj L) D {o}) where
  first : Scheme.{0}
  N : first.Modules
  line : LineBundle N
  pt : A → first
  sections : H → Γ(N,⊤)
  evaluates : ∀ x y, GeneratesNear N (pt x) (sections y) ↔ v x y ≠ 0
  f : Y ⟶ first
  coordinate : ∀ x, f ((a x).i B.basePoint) = pt (n • x)
  trivialize : onOpen ((Scheme.Modules.pullback f).obj N) (π ⁻¹ᵁ region D {o}) ≅
    onOpen L (π ⁻¹ᵁ region D {o})
  local_eq : ∀ y, let W := π ⁻¹ᵁ region D {o}
    trivialize.hom.app W ((toOpen _ W).app W (productLocal f N W (sections y))) =
      (toOpen L W).app W (prod y)

variable {B} {a : A → FiberInclusion π L M} {v : A → H →ₗ[k] k} {n : ℕ}
    {prod : H →ₗ[k] term p ((Scheme.Modules.pushforward π).obj L) D {o}}

theorem ProductOnChart.support (C : ProductOnChart B a v n prod) (x : A) (y : H) :
    GeneratesNear L ((a x).i B.basePoint) (U := π ⁻¹ᵁ region D {o}) (prod y) ↔
      v (n • x) y ≠ 0 := by
  have mem : (a x).i B.basePoint ∈ π ⁻¹ᵁ region D {o} :=
    (section_preimage (a x).sec _).le B.inside
  exact (product_near C.f C.line _ mem C.trivialize (C.sections y) (prod y) (C.local_eq y)).trans
    (by rw [C.coordinate]; exact C.evaluates _ _)

end
end ACSP.Inversion.ProjectivePair.Cech
