import ACSP.DihedralSurfaceFunctor

/-! # Testing pullback by odd multiplication on a single elliptic curve

Restrict first to z = 0, then to the horizontal curve at y = T
and all extra coordinates zero. The bundle there is constant.
For odd n this curve is preserved by [n]. Use the induced
trivialization of each pulled back bundle along the curve.
-/
namespace ACSP.Hermitian.Orders.AuxiliaryOrder
open Matrix Inversion Arithmetic.Dihedral Form.UnitPair.Frame Module
noncomputable section
variable {D V C k : Type} [DivisionRing D] [StarRing D]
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
local notation "Lₚ" => A.p • R.bundle


theorem prime_scalar [Fact r.Prime] [CharP k r] : (A.p : k) ≠ 0 := by
  intro h
  have d := (CharP.cast_eq_zero_iff k r A.p).mp h
  exact A.above.ne ((Nat.prime_dvd_prime_iff_eq Fact.out A.prime).mp d)

theorem prime_odd : Odd A.p := ⟨2*A.n,by rw [A.eq]; omega⟩

theorem fixes_two {Y : Type} [AddCommGroup Y] {T : Y} (h : (2:ℕ) • T = 0)
    {n : ℕ} (hn : Odd n) : n • T = T := by
  obtain ⟨a,rfl⟩ := hn
  rw [add_smul,mul_comm,mul_smul,h,smul_zero,zero_add,one_smul]

variable (D₀ : DivisorRestriction k (U.space R.bundle) k) (Q : SquarePullback k)

/-- The section values at the horizontal curve and functoriality of
restriction for [n]. Only the original divisor needs a Künneth basis. -/
structure CurveRestriction (D₀ : DivisorRestriction k (U.space R.bundle) k)
    (Q : SquarePullback k) where
  points : Type
  [group : AddCommGroup points]
  T : points
  nonzero : T ≠ 0
  two : (2:ℕ) • T = 0
  value : kˣ
  res : U.space R.bundle →ₗ[k] k
  via_divisor : ∀ z, res z = value.val * D₀.toDivisor z
  test : ∀ n : ℕ, n • T = T →
    ∃ t : U.space (B.pull (n • (1 : Matrix (Fin 3 ⊕ Fin m) (Fin 3 ⊕ Fin m) A.S))
        R.bundle) →ₗ[k] k, ∀ z,
      t (U.pull (n • 1) rfl z) = Q.scalar n * res z

namespace CurveRestriction
attribute [instance] group
variable {A R U D₀ Q} (T : CurveRestriction A R U D₀ Q)
include T in
theorem bijective : Function.Bijective T.res := by
  constructor
  · intro x y e
    rw [T.via_divisor,T.via_divisor] at e
    exact D₀.restrict_bijective.1 (mul_left_cancel₀ T.value.ne_zero e)
  intro x
  obtain ⟨z,h⟩ := D₀.restrict_bijective.2 (T.value.val⁻¹ * x)
  exact ⟨z,by rw [T.via_divisor,h,mul_inv_cancel_left₀ T.value.ne_zero]⟩

include T in
theorem odd_injective {n : ℕ} (odd : Odd n) (ne : (n : k) ≠ 0) :
    Function.Injective (U.pull (L := R.bundle) (n • 1) rfl) := by
  obtain ⟨t,h⟩ := T.test n (fixes_two T.two odd)
  intro x y e
  have eq := congrArg t e
  rw [h,h,Q.scalar_eq,Int.cast_natCast] at eq
  exact T.bijective.1 (mul_left_cancel₀ ne eq)

end CurveRestriction

end
end ACSP.Hermitian.Orders.AuxiliaryOrder
