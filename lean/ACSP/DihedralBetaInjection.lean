import ACSP.DihedralScalarInjection

/-! # Injectivity for the auxiliary isogeny by factoring multiplication by p -/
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
    {H₀ : Type} [AddCommGroup H₀] [Module k H₀]
    (E : OriginSequence U W R.bundle H₀) (zero : ∀ x, E.ev x = 0)

def splitTrace (inj : Function.Injective (A.betaPull R U)) :
    IsogenyTrace (A.onEvaluation F R U W E zero)
      (MonoidHom.id (Δ)) (A.other F) (A.onPower F R U) where
  pull := A.betaPull R U
  degree := A.p ^ (3+m)
  prime_to_char := by rw [Nat.cast_pow]; exact pow_ne_zero _ A.prime_scalar
  trace := ((↑(A.p ^ (3+m)) : k)) • (A.betaPull R U).leftInverse
  relation z := by
    rw [LinearMap.smul_apply,LinearMap.leftInverse_apply_of_inj
      (LinearMap.ker_eq_bot.mpr inj)]
  natural := A.beta_square F R U

variable [IsAlgClosed k] {d : ProjectivePair.Cech.AbelianInvariants k}
    (J₀ : RowData R d)

theorem injective_beta : Function.Injective (A.betaPull R J₀.ordinary) :=
  J₀.ordinary.injective_factor (β) (Matrix.scalar (J) (star A.b)) (A.p • 1)
    (A.pull_power R) A.adjoint_product.2
    (J₀.scalar_injective (r := r) R.bundle A.prime_scalar)

end
end ACSP.Hermitian.Orders.AuxiliaryOrder
