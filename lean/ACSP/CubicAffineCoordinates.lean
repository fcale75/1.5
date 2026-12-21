import ACSP.CubicChartInvolution
import ACSP.CubicCharts

/-! # The ordinary Weierstrass chart and its pullback

Only the coordinate ring of the affine part is required. In fact
surjectivity of its map to sections suffices for generation. -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace
open ACSP.Arithmetic.HamiltonSplit LocalFrameMap RationalValue
noncomputable section
variable {k : Type} [Field k] [CharP k 2] {X : Scheme.{0}} {U : X.Opens}
    {p : X ⟶ Spec (CommRingCat.of k)}
    {c : HamiltonCurve.Points k → (Spec (CommRingCat.of k) ⟶ X)}
set_option maxHeartbeats 400000

open scoped Classical
open HamiltonCurve

structure CubicAffine (p : X ⟶ Spec (CommRingCat.of k))
    (c : Points k → (Spec (CommRingCat.of k) ⟶ X)) where
  A : X.Opens
  aff : IsAffineOpen A
  off : origin (c 0) ∉ A
  on : ∀ x y h, origin (c (.some x y h)) ∈ A
  xCoord : Γ(X,A)
  yCoord : Γ(X,A)
  point : ∀ x y h, value (c (.some x y h)) (on x y h) xCoord = x ∧
    value (c (.some x y h)) (on x y h) yCoord = y
  gen : Subring.closure (insert xCoord (insert yCoord (Set.range (scalars p A)))) = ⊤
  cubic : yCoord ^ 2 + yCoord = xCoord ^ 3

namespace CubicAffine
open Polynomial

omit [CharP k 2] in
theorem generate (r : Pole.R k →+* Γ(X,U)) (s : Function.Surjective r)
    (sc : ∀ b, r (Pole.scalar k b) = scalars p U b) :
    Subring.closure (insert (r (Pole.xx k))
      (insert (r (Pole.yy k)) (Set.range (scalars p U)))) = ⊤ := by
  let S := Subring.closure (insert (r (Pole.xx k))
    (insert (r (Pole.yy k)) (Set.range (scalars p U))))
  have hx : r (Pole.xx k) ∈ S := Subring.subset_closure (by simp)
  have hy : r (Pole.yy k) ∈ S := Subring.subset_closure (by simp)
  have hc (b : k) : r (Pole.incl k (C b)) ∈ S := by
    change r (Pole.scalar k b) ∈ S
    rw [sc]
    exact Subring.subset_closure (by simp)
  have hp (f : Polynomial k) : r (Pole.incl k f) ∈ S := by
    induction f using Polynomial.induction_on' with
    | add f g hf hg => rw [map_add,map_add]; exact S.add_mem hf hg
    | monomial n b =>
      rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,map_mul,map_pow]
      exact S.mul_mem (hc b) (S.pow_mem hx _)
  apply top_unique
  intro f _
  obtain ⟨v,rfl⟩ := s f
  obtain ⟨a,b,rfl⟩ := Pole.represent v
  rw [Pole.expr,map_add,map_mul]
  exact S.add_mem (hp a) (S.mul_mem hy (hp b))

omit [CharP k 2] in
theorem pull_scalar (f : X ⟶ X) (over : f ≫ p = p) (a : k) :
    f.app U (scalars p U a) = scalars p (f ⁻¹ᵁ U) a := by
  have t : X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op ≫ f.app U =
      f.appTop ≫ X.presheaf.map (homOfLE le_top).op := f.naturality _
  let b := (Scheme.ΓSpecIso (CommRingCat.of k)).inv
  have s : (b ≫ p.appTop ≫ X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op) ≫ f.app U =
      b ≫ p.appTop ≫ X.presheaf.map (homOfLE le_top).op := by
    rw [Category.assoc,Category.assoc,t,← Category.assoc p.appTop,
      ← Scheme.Hom.comp_appTop,over]
  exact congrArg (fun m : CommRingCat.of k ⟶ Γ(X,f ⁻¹ᵁ U) => m.hom a) s

omit [CharP k 2] in
theorem pull_value (f : X ⟶ X) (x y : Spec (CommRingCat.of k) ⟶ X)
    (e : x ≫ f = y) (hx : origin x ∈ f ⁻¹ᵁ U) (hy : origin y ∈ U) (a : Γ(X,U)) :
    value x hx (f.app U a) = value y hy a := by
  subst y
  unfold value
  rw [Scheme.Hom.comp_appLE,Category.assoc]
  rfl

end CubicAffine
end
end ACSP.Inversion.ProjectivePair.Cech
