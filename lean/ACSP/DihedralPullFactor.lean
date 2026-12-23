import ACSP.DihedralOddCurve

/-! # Injectivity from the dual isogeny -/
namespace ACSP.Hermitian.Form.UnitPair.Frame.PullbackSpaces
open Matrix
noncomputable section
variable {D O C I k : Type} [DivisionRing D] [StarRing D] [Ring O] [StarRing O]
    [AddCommGroup C] [Fintype I] [DecidableEq I] {ι : OrderEmbedding O D} [Field k]
    {B : PicardAction ι I C} (U : PullbackSpaces B k) {L N : C}

theorem injective_factor (f g h : Matrix I I O) (hf : B.pull f L = N) (eq : f*g = h)
    (mono : Function.Injective (U.pull (L := L) h rfl)) :
    Function.Injective (U.pull f hf) := by
  have hg : B.pull g N = B.pull h L := by rw [← eq,U.classes,hf]
  intro x y e
  apply mono
  have t := congrArg (U.pull g hg) e
  have u : B.pull (f*g) L = B.pull h L := by rw [eq]
  rw [U.comp _ _ hg hf u,U.comp _ _ hg hf u] at t
  subst h
  exact t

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

variable [Fact r.Prime] [CharP k r]
    {D₀ : DivisorRestriction k (U.space R.bundle) k} {Q : SquarePullback k}
    (T : CurveRestriction A R U D₀ Q)

include T in
theorem beta_injective : Function.Injective (A.betaPull R U) :=
  U.injective_factor (β) (Matrix.scalar (J) (star A.b)) (A.p • 1) (A.pull_power R)
    A.adjoint_product.2 (T.odd_injective A.prime_odd A.prime_scalar)


end
end ACSP.Hermitian.Orders.AuxiliaryOrder
