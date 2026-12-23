import ACSP.DihedralPullFactor

/-! # A scaled retraction of the pullback line

Only the identity on the image of pullback is used. This construction
does not identify the retraction with the geometric trace.
-/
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
    (D₀ : DivisorRestriction k (U.space R.bundle) k) (Q : SquarePullback k)
    (E : OriginSequence U W R.bundle D₀.global)

omit [Fact r.Prime] [CharP k r] [CharZero D] in
theorem ev_zero (x : D₀.global) : E.ev x = 0 := by rw [D₀.no_sections.elim x 0,map_zero]

def bundleTrace (T : CurveRestriction A R U D₀ Q) :
    IsogenyTrace (A.onEvaluation F R U W E (A.ev_zero R U W D₀ E))
      (MonoidHom.id (Δ)) (A.other F) (A.onPower F R U) where
  pull := A.betaPull R U
  degree := A.p ^ (3+m)
  prime_to_char := by rw [Nat.cast_pow]; exact pow_ne_zero _ A.prime_scalar
  trace := ((↑(A.p ^ (3+m)) : k)) • (A.betaPull R U).leftInverse
  relation z := by
    rw [LinearMap.smul_apply,LinearMap.leftInverse_apply_of_inj
      (LinearMap.ker_eq_bot.mpr (A.beta_injective R U T))]
  natural := A.beta_square F R U


end
end ACSP.Hermitian.Orders.AuxiliaryOrder
