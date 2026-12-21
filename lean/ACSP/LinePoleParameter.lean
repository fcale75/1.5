import ACSP.LinePoleLeading
import ACSP.CurveNoParameter

/-! # A simple pole would parametrize the curve -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace
open ACSP.Arithmetic.HamiltonSplit LocalFrameMap RationalValue
noncomputable section
variable {k P : Type} [Field k] [Zero P] {X : Scheme.{0}} {U V : X.Opens}
    {p : X ⟶ Spec (CommRingCat.of k)} {r : P → (Spec (CommRingCat.of k) ⟶ X)}
    {M N L : X.Modules}
set_option maxHeartbeats 1800000

open scoped Classical
variable {E : ℕ → X.Modules}

namespace SectionPowers
variable (D : SectionPowers p r E)

variable [AlgebraicGeometry.IsIntegral X] [JacobsonSpace X] [UniversallyClosed p]
    (simple : (D.basis 1).DividesAtZero D.unit) (v : Sections p (E 1) ⊤)
    (ne : D.atPoint 1 0 v ≠ 0)

include simple ne in
theorem affine_quadratic (s : Sections p (E 2) ⊤) :
    ∃ a b c : k, ∀ x, x ≠ 0 → D.atPoint 2 x s =
      a * D.atPoint 1 x v ^ 2 + b * D.atPoint 1 x v + c := by
  let w := (D.pair 1).mul ⊤ v v
  have power (x : P) : D.atPoint 2 x w = D.atPoint 1 x v ^ 2 :=
    (D.read_pair (n := 1) (by decide) x (U := ⊤) trivial v v).trans (pow_two _).symm
  obtain ⟨a,t,ht⟩ := D.lower_pole simple (n := 1) (by decide) s w
    (by rw [power]; exact pow_ne_zero _ ne)
  obtain ⟨b,c,h⟩ := D.affine_linear simple t v ne
  exact ⟨a,b,c,fun x hx => by rw [ht x hx,power,h x hx,add_assoc]⟩

include simple ne in
theorem affine_cubic (s : Sections p (E 3) ⊤) :
    ∃ d e f g : k, ∀ x, x ≠ 0 → D.atPoint 3 x s = d * D.atPoint 1 x v ^ 3 +
      e * D.atPoint 1 x v ^ 2 + f * D.atPoint 1 x v + g := by
  let z := (D.pair 1).mul ⊤ v v
  let w := (D.pair 2).mul ⊤ z v
  have power (x : P) : D.atPoint 3 x w = D.atPoint 1 x v ^ 3 := by
    have sq : D.atPoint 2 x z = D.atPoint 1 x v ^ 2 :=
      (D.read_pair (n := 1) (by decide) x (U := ⊤) trivial v v).trans (pow_two _).symm
    refine (D.read_pair (n := 2) (by decide) x (U := ⊤) trivial z v).trans ?_
    exact (congrArg (· * D.atPoint 1 x v) sq).trans (pow_succ _ 2).symm
  obtain ⟨d,t,ht⟩ := D.lower_pole simple (n := 2) (by decide) s w
    (by rw [power]; exact pow_ne_zero _ ne)
  obtain ⟨e,f,g,h⟩ := D.affine_quadratic simple v ne t
  exact ⟨d,e,f,g,fun x hx => by rw [ht x hx,power,h x hx]; simp only [add_assoc]⟩

end SectionPowers
end
end ACSP.Inversion.ProjectivePair.Cech
