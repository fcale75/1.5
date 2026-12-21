import ACSP.PeriodFrobenius

/-! # The two directions of the comparison and compatibility with composition -/
namespace ACSP.TwoLines.Period
open Matrix OddDivision FiniteIdeles
open scoped Matrix
noncomputable section
variable {L C B : Type} [Field L] [CommRing C] [Algebra L C] [CommRing B] [Algebra L B]

variable (p : GL (Fin 2) C) (t : Cˣ)

theorem transport_inverse {A D : Two L} {n : ℕ} (h : transport p t n A = extend C D) :
    transport p⁻¹ t⁻¹ n D = extend C A := by
  rw [transport,← h,transport]
  change (t⁻¹).val ^ n • (p.val * (t.val ^ n • (p.inv * extend C A * p.val)) * p.inv) = _
  rw [Matrix.mul_smul,Matrix.smul_mul,← Matrix.mul_assoc,← Matrix.mul_assoc,p.val_inv,
    one_mul,Matrix.mul_assoc,p.val_inv,mul_one,smul_smul,← mul_pow,← Units.val_mul,
    inv_mul_cancel,Units.val_one,one_pow,one_smul]

theorem transport_inj [Nontrivial C] (n : ℕ) : Function.Injective (transport (L := L) p t n) := by
  intro A D h
  have e := (transport_eq p t n A _).mp h
  rw [← (transport_eq p t n D _).mp rfl] at e
  have r := congrArg (fun M : Two C => ((t⁻¹).val ^ n) • M * p.inv) e
  simp only [smul_smul,← mul_pow,← Units.val_mul,inv_mul_cancel,Units.val_one,
    one_pow,one_smul,Matrix.mul_assoc,p.val_inv,mul_one] at r
  exact extend_inj r

theorem transport_mul (n m : ℕ) (A D : Two L) :
    transport p t (n+m) (A*D) = transport p t n A * transport p t m D := by
  rw [transport,transport,transport,map_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,pow_add]
  have e (M : Two C) : p.val * (p.inv * M) = M := by
    rw [← Matrix.mul_assoc,p.val_inv,one_mul]
  simp only [Matrix.mul_assoc,e]

theorem transport_invariant_iff [Nontrivial C] (f : C →ₐ[L] C) (Q : GL (Fin 2) L)
    (a : L) (ft : f t.val = t.val * algebraMap L C a)
    (fp : p.val = extend C Q.val * send f p.val) (n : ℕ) (A : Two L) :
    send f (transport p t n A) = transport p t n A ↔
      A * Q.val = a^n • (Q.val * A) := by
  refine ⟨fun h => ?_,transport_change f p p t t Q.val a ft fp⟩
  let D := a^n • (Q.val * A) * Q.inv
  have rel : D * Q.val = a^n • (Q.val * A) := by
    unfold D
    rw [Matrix.mul_assoc,Q.inv_val,mul_one]
  have eq : A = D := transport_inj p t n
    (h.symm.trans (transport_change f p p t t Q.val a ft fp rel))
  exact (congrArg (fun X => X * Q.val) eq).trans rel

end
end ACSP.TwoLines.Period
