import ACSP.DihedralBundleTrace

/-! # The normalized inversion on cohomology -/
namespace ACSP.Hermitian.Form.UnitPair.Frame.PullbackSpaces
open Matrix
noncomputable section
variable {D O C I k : Type} [DivisionRing D] [StarRing D] [Ring O] [StarRing O]
    [AddCommGroup C] [Fintype I] [DecidableEq I] {ι : OrderEmbedding O D} [Field k]
    {B : PicardAction ι I C} (U : PullbackSpaces B k) {L N : C}
    (e : B.pull (-1) L = L) (d : B.pull (-1) N = N)

theorem twice (x : U.space L) : U.pull (-1) e (U.pull (-1) e x) = x := by
  have h : B.pull (-1 * -1) L = L := by rw [neg_mul_neg,one_mul,B.identity]
  rw [U.comp _ _ e e h]
  simp only [neg_mul_neg,one_mul,U.one]

def inversion (e : B.pull (-1) L = L) : U.space L ≃ₗ[k] U.space L where
  toLinearMap := U.pull (-1) e
  invFun := U.pull (-1) e
  left_inv := U.twice e
  right_inv := U.twice e

theorem inversion_square (f : Matrix I I O) (hf : B.pull f L = N) (x : U.space L) :
    U.inversion d (U.pull f hf x) = U.pull f hf (U.inversion e x) :=
  U.square (-1) f f (-1) d hf hf e (by rw [mul_neg_one,neg_one_mul]) x

end
end ACSP.Hermitian.Form.UnitPair.Frame.PullbackSpaces

namespace ACSP.Hermitian.Orders.AuxiliaryOrder
open Matrix Inversion Arithmetic.Dihedral Form.UnitPair.Frame Module
noncomputable section
variable {D V C k : Type} [DivisionRing D] [StarRing D] [CharZero D]
    [AddCommGroup V] [Module Dᵐᵒᵖ V] {H : Form Dᵐᵒᵖ V} {P : H.UnitPair} {m : ℕ}
    {r : ℕ} (A : AuxiliaryOrder D r) (F : P.Frame m)
    [Field k] [AddCommGroup C]
    {B : PicardAction (inclusion A.S) (Fin 3 ⊕ Fin m) C} (R : EllipticRows B)
    (U W : PullbackSpaces B k)
local notation "J" => Fin 3 ⊕ Fin m
local notation "ι" => inclusion A.S
local notation "Δ" => F.levelTwo (ι)
local notation "mat" => F.integralRep (ι)
local notation "β" => Matrix.scalar (Fin 3 ⊕ Fin m) A.b
local notation "L" => R.bundle
local notation "Lₚ" => A.p • R.bundle

omit [CharZero D] in
theorem minus_bundle : B.pull (-1) R.bundle = R.bundle := by
  rw [B.minus,B.identity,R.symmetric]

omit [CharZero D] in
theorem minus_power : B.pull (-1) (Lₚ) = Lₚ := by rw [map_nsmul,A.minus_bundle]

theorem inversion_beta (x : U.space L) :
    U.inversion (A.minus_power R) (A.betaPull R U x) =
      A.betaPull R U (U.inversion (A.minus_bundle R) x) :=
  U.inversion_square (A.minus_bundle R) (A.minus_power R) (β) (A.pull_power R) x

theorem inversion_level (g : Δ) (v : U.space (Lₚ)) :
    U.inversion (A.minus_power R) (A.onPower F R U g v) =
      A.onPower F R U g (U.inversion (A.minus_power R) v) :=
  U.inversion_square (A.minus_power R) (A.minus_power R) ((mat) g⁻¹)
    (A.power_invariant F R A.p g⁻¹) v


end
end ACSP.Hermitian.Orders.AuxiliaryOrder
