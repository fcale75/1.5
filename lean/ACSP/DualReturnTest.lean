import ACSP.CurvePointTests

/-! # Applying the return map to division points on the quotient -/
namespace ACSP.Arithmetic.HamiltonSplit.TateQuotient
open Hermitian Module Topology NumberField IsDedekindDomain Filter Inversion Sp Sp.Parameter
open HamiltonCurve Pole PrimeTate
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
  OddPlace.prime_fact OddPlace.padicAlgebra OddPlace.scalar_continuous OddPlace.finite
open scoped Classical
variable {F I J k X : Type} [Field F] [NumberField F] [Fintype I]
    [Field k] [CharP k 2] [AddCommGroup X] {B : TatePower F I k J}
    (q : TateQuotient B X)

variable (v : OddPlace F)

def part (n : ℕ) : standardGroup (I := I) v →+ X where
  toFun y := q.component v (((v.p : FieldAt v)^n)⁻¹ • y.val)
  map_zero' := by rw [AddSubgroup.coe_zero,smul_zero,map_zero]
  map_add' y z := by rw [AddSubgroup.coe_add,smul_add,map_add]

theorem part_top (n : ℕ) (y : standardGroup (I := I) v) :
    v.p^n • q.part v n y = 0 := by
  change v.p^n • q.component v _ = 0
  rw [← map_nsmul,← Nat.cast_smul_eq_nsmul (FieldAt v),Nat.cast_pow,
    smul_inv_smul₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr v.prime.ne_zero))]
  exact (q.component_zero _ _).mpr y.property

theorem part_step (n : ℕ) (y : standardGroup (I := I) v) :
    v.p • q.part v (n+1) y = q.part v n y := by
  change v.p • q.component v _ = q.component v _
  rw [← map_nsmul,← Nat.cast_smul_eq_nsmul (FieldAt v),smul_smul,pow_succ,
    mul_inv_rev,← mul_assoc,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr v.prime.ne_zero),one_mul]

def returns (s : J) : DivisionTest (standardGroup (I := I) v) k v.p where
  point n := (Pi.evalAddMonoidHom _ s).comp (q.isogeny.toPower.comp (q.part v n))
  killed n y := by
    change v.p^n • q.isogeny.toPower (q.part v n y) s = 0
    rw [← Pi.smul_apply,← map_nsmul,q.part_top,map_zero,Pi.zero_apply]
  step n y := by
    change v.p • q.isogeny.toPower (q.part v (n+1) y) s = q.isogeny.toPower (q.part v n y) s
    rw [← Pi.smul_apply,← map_nsmul,q.part_step]

variable [IsAlgClosed k]

def coordinateTest (s : J) : Points k →+ (standardGroup (I := I) v →+ Additive kˣ) :=
  DivisionTest.character (DivisionBasis.all_primes (has_omega k).some v.p v.odd)
    (q.returns v s) v.odd

theorem coordinate_pair (s : J) {n : ℕ} {P : Points k} (hp : v.p^n • P = 0)
    (y : standardGroup (I := I) v) :
    q.coordinateTest v s P y =
      ((polynomialSections k v.p v.odd).level n).pair P (q.isogeny.toPower (q.part v n y) s) := by
  let T := DivisionBasis.all_primes (has_omega k).some v.p v.odd
  have e := T.primary_eq v.odd hp
  have h := DivisionTest.eval T (q.returns v s) v.odd (x := P) (n := n) (by rw [e,hp]) y
  rw [e] at h
  exact h

end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient
