import ACSP.ScaledWeil
import ACSP.DiagonalCharacter
import Mathlib.FieldTheory.Finite.Basic

/-!
# Passing from a local character to the residue field

The character on the residue field is obtained by evaluating on a
lift divided by the uniformizer. Triviality on the integers gives
independence of the lift. Self-duality gives nontriviality.
-/
namespace ACSP.Sp.Gauss
open Parameter
noncomputable section

variable {P k F : Type} [NontriviallyNormedField P] [Field k] [Field F]
    {O : Subring P} {π : O} {r : O →+* F} {ψ : P → kˣ} {ψ₀ : F → kˣ}

structure Reduction (π : O) (r : O →+* F) : Prop where
  nz : π.val ≠ 0
  red : r π = 0
  units : ∀ a, r a ≠ 0 → IsUnit a
  kernel : ∀ a, r a = 0 → π ∣ a
  surj : Function.Surjective r

structure ResidueDatum (π : O) (r : O →+* F) (ψ : P → kˣ) (ψ₀ : F → kˣ)
    : Prop extends Reduction π r where
  induce : ∀ z : O, ψ (π.val⁻¹ * z.val) = ψ₀ (r z)
  plus : ∀ a b, ψ₀ (a+b) = ψ₀ a * ψ₀ b
  nt : ∃ z, ψ₀ z ≠ 1

theorem Reduction.character (R : Reduction π r) (A : Base O ψ) :
    ∃ χ : F → kˣ, ResidueDatum π r ψ χ := by
  choose lift right using R.surj
  let χ := fun a => ψ (π.val⁻¹ * (lift a).val)
  have eq (z : O) : ψ (π.val⁻¹ * z.val) = χ (r z) := by
    obtain ⟨b,hb⟩ := R.kernel (z - lift (r z)) (by rw [map_sub,right,sub_self])
    have h : z.val - (lift (r z)).val = π.val * b.val := congrArg Subtype.val hb
    rw [sub_eq_iff_eq_add.mp h,mul_add,inv_mul_cancel_left₀ R.nz,A.add,A.trivial _ b.property,one_mul]
  refine ⟨χ,R,eq,?_,?_⟩
  · intro a b
    obtain ⟨x,rfl⟩ := R.surj a
    obtain ⟨y,rfl⟩ := R.surj b
    rw [← map_add,← eq,← eq,← eq,Subring.coe_add,mul_add,A.add]
  by_contra! h
  have inv : π.val⁻¹ ∈ O := A.detect _ fun x hx => (eq ⟨x,hx⟩).trans (h _)
  have e : π * (⟨π.val⁻¹,inv⟩ : O) = 1 := Subtype.ext (mul_inv_cancel₀ R.nz)
  have bad := congrArg r e
  rw [map_mul,R.red,zero_mul,map_one] at bad
  exact zero_ne_one bad

theorem from_prime {t : ℕ} [Fact t.Prime] {r₀ : O →+* ZMod t} {χ : ZMod t → kˣ}
    (C : Picard.Conductor π r₀ ψ χ) : ResidueDatum π r₀ ψ χ :=
  ⟨⟨C.nz,C.red,C.units,C.kernel,fun i => ⟨i.val,by rw [map_natCast,ZMod.natCast_zmod_val]⟩⟩,
    C.induce,C.plus,C.nt⟩

theorem ResidueDatum.card [Fintype F] (C : ResidueDatum π r ψ ψ₀) :
    (Fintype.card F : k) ≠ 0 := by
  obtain ⟨p,hp,n,prime,eq⟩ := FiniteField.card' F
  rw [eq,Nat.cast_pow]
  apply pow_ne_zero
  intro z
  have : Fact p.Prime := ⟨prime⟩
  have : CharP k p := (CharP.charP_iff_prime_eq_zero prime).mpr z
  obtain ⟨a,ne⟩ := C.nt
  have zero : ψ₀ 0 = 1 := by
    apply mul_left_cancel (a := ψ₀ 0)
    rw [← C.plus,add_zero,mul_one]
  have h (m : ℕ) : ψ₀ (m • a) = (ψ₀ a)^m := by
    induction m with
    | zero => rw [zero_smul,zero,pow_zero]
    | succ m ih => rw [succ_nsmul,C.plus,ih,pow_succ]
  apply ne
  apply Units.ext
  apply frobenius_inj k p
  rw [Units.val_one,map_one,frobenius_def,← Units.val_pow_eq_pow_val,← h,nsmul_eq_mul,
    CharP.cast_eq_zero F p,zero_mul,zero,Units.val_one]

theorem Reduction.odd [CharZero P] (r : O →+* F) (A : Base O ψ) : ringChar F ≠ 2 := by
  intro e
  have : CharP F 2 := ringChar.eq_iff.mp e
  let h : O := ⟨(2:P)⁻¹,A.half⟩
  have eq : (2:O) * h = 1 := Subtype.ext (mul_inv_cancel₀ (two_ne_zero : (2:P) ≠ 0))
  have d := congrArg r eq
  rw [map_mul,map_ofNat,CharTwo.two_eq_zero,zero_mul,map_one] at d
  exact zero_ne_one d

end
end ACSP.Sp.Gauss
