import ACSP.PELDeligneReal
import Mathlib.Tactic.Module

/-! # Splitting under conjugation by a complex structure -/
namespace ACSP.Picard.Sim.PEL
noncomputable section
local notation "ι" => Complex.I
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable (jOp : Module.End ℂ V) (sqJ : ∀ x : V, jOp (jOp x) = -x)
    (spaceX : Submodule ℂ (Module.End ℂ V)) (stable : ∀ X : Module.End ℂ V, X ∈ spaceX → jOp * X - X * jOp ∈ spaceX)

include sqJ stable in
theorem commute_parts {X : Module.End ℂ V} (mem : X ∈ spaceX) :
    ∃ A ∈ spaceX, ∃ B ∈ spaceX, X = A + B ∧ (∀ x : V, jOp (A x) = A (jOp x)) ∧
      (∀ x : V, jOp (B x) = -B (jOp x)) ∧ jOp * B ∈ spaceX := by
  let B : Module.End ℂ V := (-1/4 : ℂ) • (jOp * (jOp * X - X * jOp) - (jOp * X - X * jOp) * jOp)
  have b : B ∈ spaceX := spaceX.smul_mem _ (stable _ (stable _ mem))
  have applyB (x : V) : B x = (1/2 : ℂ) • (X x + jOp (X (jOp x))) := by
    simp only [B,LinearMap.smul_apply,LinearMap.sub_apply,Module.End.mul_apply,map_sub,
      sqJ,map_neg]
    module
  have anti (x : V) : jOp (B x) = -B (jOp x) := by
    rw [applyB,applyB,map_smul,map_add,sqJ,sqJ,map_neg,map_neg]
    module
  refine ⟨X-B,spaceX.sub_mem mem b,B,b,(sub_add_cancel X B).symm,?_,anti,?_⟩
  · intro x
    rw [LinearMap.sub_apply,LinearMap.sub_apply,map_sub,anti,applyB,sqJ,map_neg,map_neg]
    module
  have eq : jOp * B = (1/2 : ℂ) • (jOp * B - B * jOp) := by
    apply LinearMap.ext
    intro x
    simp only [LinearMap.smul_apply,LinearMap.sub_apply,Module.End.mul_apply,anti]
    module
  rw [eq]
  exact spaceX.smul_mem _ (stable B b)

def eigPart (B : Module.End ℂ V) (u : ℂ) : Module.End ℂ V := (1/2 : ℂ) • (B - u • (jOp * B))

theorem eigPart_add (B : Module.End ℂ V) (u : ℂ) : eigPart jOp B u + eigPart jOp B (-u) = B := by
  unfold eigPart
  module

theorem eigPart_mem (B : Module.End ℂ V) (u : ℂ) (h : B ∈ spaceX) (t : jOp * B ∈ spaceX) :
    eigPart jOp B u ∈ spaceX :=
  spaceX.smul_mem _ (spaceX.sub_mem h (spaceX.smul_mem _ t))

include sqJ in
theorem eigPart_apply (B : Module.End ℂ V) (anti : ∀ x : V, jOp (B x) = -B (jOp x)) (u : ℂ) (hu : u*u = -1)
    (x : V) : jOp (eigPart jOp B u x) = u • eigPart jOp B u x ∧
      eigPart jOp B u (jOp x) = (-u) • eigPart jOp B u x := by
  have e : B (jOp x) = -jOp (B x) := by rw [anti,neg_neg]
  simp only [eigPart,LinearMap.smul_apply,LinearMap.sub_apply,Module.End.mul_apply,
    map_smul,map_sub,e,map_neg,sqJ,smul_sub,smul_neg]
  have a : u • ((1/2 : ℂ) • (u • jOp (B x))) = - ((1/2 : ℂ) • jOp (B x)) := by
    rw [smul_comm u (1/2 : ℂ),smul_smul u u,hu,neg_one_smul,smul_neg]
  simp only [neg_smul,a]
  constructor <;> module

end
end ACSP.Picard.Sim.PEL

