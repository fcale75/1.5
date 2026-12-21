import ACSP.PointGermRing

/-! # Pullback of a germ and division by a germ with nonzero value -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace
open ACSP.Arithmetic.HamiltonSplit
noncomputable section
variable {k P : Type} [Field k] {X : Scheme.{0}} {U V : X.Opens}
    {p : X ⟶ Spec (CommRingCat.of k)} {r : P → (Spec (CommRingCat.of k) ⟶ X)}
    {L : X.Modules}
set_option maxHeartbeats 1200000
open LocalFrameMap RationalValue

namespace PointGerm
variable (r : P → (Spec (CommRingCat.of k) ⟶ X))

variable {r} {x : P} {f g : P → k}

theorem pull_value (j : X ⟶ X) (y : Spec (CommRingCat.of k) ⟶ X)
    (a : Γ(X,U)) (h : origin (y ≫ j) ∈ U) :
    value y (U := j ⁻¹ᵁ U) h (j.app U a) = value (y ≫ j) h a := by
  unfold value
  rw [Scheme.Hom.comp_appLE,Category.assoc]
  rfl

theorem Regular.pull (t : P → P) (j : X ⟶ X) (hj : ∀ y, r y ≫ j = r (t y))
    (hf : Regular r (t x) f) : Regular r x (fun y => f (t y)) := by
  obtain ⟨U,hx,a,ha⟩ := hf
  refine ⟨j ⁻¹ᵁ U,show origin (r x ≫ j) ∈ U by rwa [hj],j.app U a,fun y hy => ?_⟩
  refine (pull_value j (r y) a hy).trans ?_
  have e (z : Spec (CommRingCat.of k) ⟶ X) (hz : z = r (t y)) (m : origin z ∈ U) :
      value z m a = f (t y) := by
    subst z
    exact ha (t y) m
  exact e _ (hj y) hy

theorem Regular.cancel (hf : Regular r x f) (nz : f x ≠ 0) (hg : Regular r x (f*g)) :
    Regular r x g := by
  obtain ⟨A,ha,a,h⟩ := hf
  obtain ⟨B,hb,b,l⟩ := hg
  have mem : origin (r x) ∈ X.basicOpen a := by
    by_contra bad
    exact nz ((h x ha).symm.trans ((RationalValue.basic (r x) ha a).mp bad))
  let W := X.basicOpen a ⊓ B
  let i : W ≤ X.basicOpen a := inf_le_left
  let j : W ≤ B := inf_le_right
  obtain ⟨u,hu⟩ := unit_on_smaller a i
  refine ⟨W,⟨mem,hb⟩,(u⁻¹).val * X.presheaf.map (homOfLE j).op b,fun y hy => ?_⟩
  have e : value (r y) hy u.val = f y := by rw [hu,restrict_value,h]
  rw [map_mul,restrict_value,l,Pi.mul_apply,← e,← mul_assoc,← map_mul,Units.inv_mul,map_one,one_mul]

end PointGerm
end
end ACSP.Inversion.ProjectivePair.Cech
