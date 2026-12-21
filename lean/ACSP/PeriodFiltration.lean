import ACSP.PeriodMatrices

/-! # The filtration with jumps zero and one

Write a column in filtration zero as an integral column plus
a simple pole whose coefficient is in the first filtration step.
The inverse comparison carries that step into multiples of t. -/
namespace ACSP.TwoLines.Period
open Matrix OddDivision FiniteIdeles
open scoped Matrix
noncomputable section
variable {L C B : Type} [Field L] [CommRing C] [Algebra L C] [CommRing B] [Algebra L B]

variable {O : Subalgebra L C} {t : Cˣ} {p : GL (Fin 2) C}
    {F : Submodule L (Fin 2 → L)}

theorem integral.add {M N : Two C}
    (a : integral O M) (b : integral O N) : integral O (M+N) :=
  fun i j => O.add_mem (a i j) (b i j)

theorem integral.scale {M : Two C} {a : C} (ha : a ∈ O)
    (b : integral O M) : integral O (a • M) :=
  fun i j => O.mul_mem ha (b i j)

def columns (F : Submodule L (Fin 2 → L)) (U : Two L) : Prop :=
  ∀ b, (fun i => U i b) ∈ F

structure Adapted (O : Subalgebra L C) (t : Cˣ) (p : GL (Fin 2) C)
    (F : Submodule L (Fin 2 → L)) : Prop where
  regular : t.val ∈ O
  inverse : integral O p.inv
  step : ∀ U, columns F U → integral O ((t⁻¹).val • (p.inv * extend C U))
  expansion : ∃ (Q M : Two C) (U : Two L), integral O Q ∧ integral O M ∧ columns F U ∧
    p.val = Q + (t⁻¹).val • (extend C U * M)

theorem Adapted.integral_transport (h : Adapted O t p F) {n : ℕ} {A : Two L}
    (pres : n = 0 → ∀ v ∈ F, A *ᵥ v ∈ F) :
    integral O (transport p t n A) := by
  obtain ⟨Q,M,U,hQ,hM,hU,e⟩ := h.expansion
  have h₁ := h.inverse.mul (integral.extend O A)
  rw [transport,e,Matrix.mul_add,smul_add]
  apply (integral.scale (O.pow_mem h.regular n) (h₁.mul hQ)).add
  rw [Matrix.mul_smul,← Matrix.mul_assoc,Matrix.mul_assoc p.inv,← map_mul,
    ← Matrix.smul_mul,← Matrix.smul_mul]
  apply integral.mul _ hM
  cases n with
  | zero =>
    rw [pow_zero,one_smul]
    apply h.step
    intro b
    exact pres rfl _ (hU b)
  | succ m =>
    rw [smul_smul,pow_succ,mul_assoc,← Units.val_mul,mul_inv_cancel,Units.val_one,mul_one]
    exact integral.scale (O.pow_mem h.regular m) (h.inverse.mul (integral.extend O _))

end
end ACSP.TwoLines.Period
