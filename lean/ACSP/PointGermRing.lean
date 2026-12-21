import ACSP.LineFrameGerms

/-! # The ring of functions on rational points regular at a specified point -/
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

def Regular (x : P) (f : P → k) : Prop :=
  ∃ W : X.Opens, origin (r x) ∈ W ∧ ∃ a : Γ(X,W),
    ∀ y (hy : origin (r y) ∈ W), value (r y) hy a = f y

variable {r} {x : P} {f g : P → k}

theorem Regular.add (hf : Regular r x f) (hg : Regular r x g) : Regular r x (f+g) := by
  obtain ⟨A,ha,a,h⟩ := hf
  obtain ⟨B,hb,b,l⟩ := hg
  let i : A ⊓ B ≤ A := inf_le_left
  let j : A ⊓ B ≤ B := inf_le_right
  refine ⟨A ⊓ B,⟨ha,hb⟩,X.presheaf.map (homOfLE i).op a +
    X.presheaf.map (homOfLE j).op b,fun y hy => ?_⟩
  rw [map_add,restrict_value,restrict_value,h,l,Pi.add_apply]

theorem Regular.mul (hf : Regular r x f) (hg : Regular r x g) : Regular r x (f*g) := by
  obtain ⟨A,ha,a,h⟩ := hf
  obtain ⟨B,hb,b,l⟩ := hg
  let i : A ⊓ B ≤ A := inf_le_left
  let j : A ⊓ B ≤ B := inf_le_right
  refine ⟨A ⊓ B,⟨ha,hb⟩,X.presheaf.map (homOfLE i).op a *
    X.presheaf.map (homOfLE j).op b,fun y hy => ?_⟩
  rw [map_mul,restrict_value,restrict_value,h,l,Pi.mul_apply]

def ring (rat : ∀ x, r x ≫ p = 𝟙 _) (x : P) : Subalgebra k (P → k) where
  carrier := {f | Regular r x f}
  one_mem' := ⟨⊤,trivial,1,fun _ _ => map_one _⟩
  zero_mem' := ⟨⊤,trivial,0,fun _ _ => map_zero _⟩
  add_mem' := Regular.add
  mul_mem' := Regular.mul
  algebraMap_mem' c := ⟨⊤,trivial,scalars p ⊤ c,fun y hy =>
    RationalValue.constant (r y) (rat y) hy c⟩

end PointGerm
end
end ACSP.Inversion.ProjectivePair.Cech
