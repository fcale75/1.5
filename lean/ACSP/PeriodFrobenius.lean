import ACSP.PeriodMatrices

/-! # Transporting a map between period matrices

For Frobenius take a = 2 and Q the Frobenius matrix. For translation
in the logarithmic variable take a = 1 and Q = 1 + N. -/
namespace ACSP.TwoLines.Period
open Matrix OddDivision FiniteIdeles
open scoped Matrix
noncomputable section
variable {L C B : Type} [Field L] [CommRing C] [Algebra L C] [CommRing B] [Algebra L B]

theorem transport_change (f : C →ₐ[L] B) (p : GL (Fin 2) C) (q : GL (Fin 2) B)
    (t : Cˣ) (u : Bˣ) (Q : Two L) (a : L)
    (ft : f t.val = u.val * algebraMap L B a)
    (fp : q.val = extend B Q * send f p.val)
    {A D : Two L} {n : ℕ} (rel : D * Q = a^n • (Q*A)) :
    send f (transport p t n A) = transport q u n D := by
  have h := congrArg (send f) ((transport_eq p t n A _).mp rfl)
  rw [send_smul,map_pow,ft,map_mul,send_extend,map_mul] at h
  symm
  apply (transport_eq q u n D _).mpr
  rw [fp,← Matrix.mul_assoc,← map_mul,rel,extend_smul,map_pow,map_mul,
    Matrix.smul_mul,Matrix.mul_assoc,Matrix.mul_assoc,← h,mul_pow,← smul_smul,
    Matrix.mul_smul,Matrix.mul_smul]

theorem transport_log (f : C →ₐ[L] C) (p : GL (Fin 2) C) (t : Cˣ) (N : Two L)
    (ft : f t.val = t.val) (fp : p.val = extend C (1+N) * send f p.val)
    {A : Two L} (comm : A * N = N * A) (n : ℕ) :
    send f (transport p t n A) = transport p t n A :=
  transport_change f p p t t (1+N) 1 (by rw [ft,map_one,mul_one]) fp
    (by rw [one_pow,one_smul,Matrix.mul_add,Matrix.add_mul,mul_one,one_mul,comm])

end
end ACSP.TwoLines.Period
