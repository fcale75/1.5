import ACSP.DihedralEllipticRows

/-! # The polarization of the product bundle -/
namespace ACSP.Hermitian.Form.UnitPair.Frame
open Matrix Inversion
noncomputable section
variable {D O C I : Type} [DivisionRing D] [StarRing D] [Ring O] [StarRing O]
    [AddCommGroup C] [Fintype I] [DecidableEq I] {ι : OrderEmbedding O D}
variable {m : ℕ}
local notation "J" => Fin 3 ⊕ Fin m
namespace EllipticRows
variable {B : PicardAction ι (Fin 3 ⊕ Fin m) C} (R : EllipticRows B)
local notation "x₀" => (Sum.inl (0 : Fin 3) : Fin 3 ⊕ Fin m)
local notation "y₀" => (Sum.inl (1 : Fin 3) : Fin 3 ⊕ Fin m)
local notation "z₀" => (Sum.inl (2 : Fin 3) : Fin 3 ⊕ Fin m)

theorem polar_bundle : B.polar R.bundle = theta D m := by
  rw [bundle,map_add,map_add,R.polar_poincare,R.polar_axis,map_sum]
  simp only [R.same_degree,R.polar_axis]
  ext i j
  simp only [Matrix.add_apply,Matrix.sum_apply,Matrix.single_apply,theta,of_apply]
  rcases i with i|i <;> rcases j with j|j
  · fin_cases i <;> fin_cases j <;> simp [swap,Equiv.swap_apply_def]
  · fin_cases i <;> simp [swap,Equiv.swap_apply_def]
  · simp [swap,Equiv.swap_apply_def]
  simp [swap,Equiv.swap_apply_def,ite_and]

variable [CharZero D]

theorem pull_similitude (g : Matrix (J) (J) O) (level : ∃ X, g = 1 + X + X)
    {p : ℕ} (odd : Odd p)
    (h : (ι.inc.mapMatrix g)ᴴ * theta D m * ι.inc.mapMatrix g = p • theta D m) :
    B.pull g R.bundle = p • R.bundle := by
  apply B.odd_pull R.symmetric g level odd
  rwa [R.polar_bundle]

variable {V : Type} [AddCommGroup V] [Module Dᵐᵒᵖ V] {H : Form Dᵐᵒᵖ V}
    {P : H.UnitPair} (A : P.Frame m)

theorem invariant (g : A.levelTwo ι) : B.pull (A.integralRep ι g) R.bundle = R.bundle := by
  have h := R.pull_similitude (A.integralRep ι g) (A.integral_level ι g) (p := 1) odd_one
  rw [A.rep_map ι g,one_smul,one_smul] at h
  exact h (A.rosati _)

end EllipticRows
end
end ACSP.Hermitian.Form.UnitPair.Frame
