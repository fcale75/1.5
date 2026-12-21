import ACSP.LinePoleParameter

/-! # The degree-one space is spanned by the section cutting out the origin

A section not vanishing at the origin would give a polynomial parameter
on the affine curve, with x of degree at most two and y of degree at most
three. The coefficient of degree five in the equation rules this out. -/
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

open HamiltonCurve
namespace SectionPowers
variable [CharP k 2] [IsAlgClosed k] [AlgebraicGeometry.IsIntegral X]
    [JacobsonSpace X] [UniversallyClosed p]
    {c : Points k → (Spec (CommRingCat.of k) ⟶ X)} (D : SectionPowers p c E)

theorem span_from_xy (simple : (D.basis 1).DividesAtZero D.unit)
    (u : Sections p (E 2) ⊤) (v : Sections p (E 3) ⊤)
    (hx : ∀ x y h, D.atPoint 2 (.some x y h) u = x)
    (hy : ∀ x y h, D.atPoint 3 (.some x y h) v = y)
    (w : Sections p (E 1) ⊤) : ∃ a : k, w = a • D.unit := by
  apply D.vanishing_multiple simple
  by_contra ne
  obtain ⟨a,b,c₀,xx⟩ := D.affine_quadratic simple w ne u
  obtain ⟨d,e,f,g,yy⟩ := D.affine_cubic simple w ne v
  apply no_parameter a b c₀ d e f g
  intro x y h
  have nz : (WeierstrassCurve.Affine.Point.some x y h : Points k) ≠ 0 := by simp
  exact ⟨D.atPoint 1 (.some x y h) w,(xx _ nz).symm.trans (hx x y h),
    (yy _ nz).symm.trans (hy x y h)⟩

end SectionPowers
end
end ACSP.Inversion.ProjectivePair.Cech
