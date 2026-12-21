import ACSP.CechEvaluation

/-!
# An invariant class with evaluation one

A section τ of L around the origin with value one gives the invariant
section τ·sτ of the square. Extend it by the zero section on each of
the other opens as a Čech zero-cochain. The class constructed from
this cochain is fixed, but none of its lifts is fixed.
-/
namespace ACSP.Inversion.Cover
noncomputable section
variable {k : Type} [Field k] {D : Cover k}

structure Square (D : Cover k) where
  L : Type
  [group : AddCommGroup L]
  [module : Module k L]
  s : L →ₗ[k] L
  inv : Function.Involutive s
  fiber : L →ₗ[k] k
  rigid : ∀ x, fiber (s x) = fiber x
  mul : L →ₗ[k] L →ₗ[k] D.C 0
  symm : ∀ x y, mul x y = mul y x
  act : ∀ x y, D.s 0 (mul x y) = mul (s x) (s y)
  point : ∀ x y, D.ev (mul x y) = fiber x * fiber y
  τ : L
  one : fiber τ = 1

namespace Square
variable (B : Square D)

def localSection : D.C 0 := B.mul B.τ (B.s B.τ)

theorem fixed : D.s 0 B.localSection = B.localSection := by
  rw [localSection,B.act,B.inv,B.symm]

theorem unit : D.ev B.localSection = 1 := by
  rw [localSection,B.point,B.rigid,B.one,mul_one]

def seq := D.evaluation B.localSection B.unit

variable [CharP k 2]

theorem witness : ∃ z, B.seq.Value D.onIdeal z 1 ∧
    ∀ w, B.seq.π w = z → B.seq.π (D.onIdeal w) = z ∧ D.onIdeal w ≠ w := by
  obtain ⟨z,h⟩ := D.inversion B.localSection B.unit B.fixed
  refine ⟨z,h,?_⟩
  intro w hw
  have e : D.onIdeal w - w = B.seq.ι 1 :=
    h.lift (D.rigid B.localSection B.unit) hw
  constructor
  · rw [sub_eq_iff_eq_add.mp e,map_add,B.seq.kill,zero_add,hw]
  · intro same
    rw [same,sub_self] at e
    exact one_ne_zero (B.seq.inj (e.symm.trans (map_zero _).symm))

end Square
end
end ACSP.Inversion.Cover
