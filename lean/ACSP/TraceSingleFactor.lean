import ACSP.TraceFactorColumns

/-! # The trace matrix on the selected factor -/
namespace ACSP.Inversion.Index
open NumberField Matrix Module Hermitian Hermitian.QuaternionModel Hermitian.QuaternionModel.Hamilton
open scoped Quaternion Matrix
noncomputable section
variable {F I B V : Type} [Field F] [NumberField F]
    [Fintype I] [DecidableEq I] [DivisionRing B] [StarRing B] [Algebra F B]
    [AddCommGroup V] [Module B V] {H : Form B V} {σ : F →+* ℝ} {e : V} {a : F}
    {m : ℕ} (sig : Signature H σ e a) (b : Basis I ℚ F) (i : Fin 3 ⊕ Fin m)

def traceSingle : Matrix I I ℚ :=
  Matrix.of fun u v => Algebra.trace ℚ F ((sig.diagonal m i).val * b u * b v)

theorem traceSingle_real :
    (Rat.castHom ℝ).mapMatrix (traceSingle sig b i) = form b (sig.diagonal m i).val := by
  ext u v
  simp [traceSingle,form]

theorem traceSingle_restriction (p q : I) :
    polarization b (sig.diagonal m) (i,p) (i,q) =
      (algebraMap ℚ Rational).mapMatrix (traceSingle sig b i) p q := by
  simp [polarization,value,traceSingle]

theorem traceSingle_pullback (N r : ℕ) :
    let g := factorColumns (fun j : I => (i,j)) N
    let A := (algebraMap ℚ Rational).mapMatrix (traceSingle sig b i)
    gᴴ * (r • polarization b (sig.diagonal m)) * g =
      (N : Matrix I I Rational) * (r • A) *
        (N : Matrix I I Rational) := by
  intro g A
  rw [← (Nat.cast_commute N ((N : Matrix I I Rational) * (r • A))).eq,
    ← nsmul_eq_mul, ← nsmul_eq_mul]
  ext p q : 1
  rw [column_restriction,Matrix.smul_apply,traceSingle_restriction]
  rw [Matrix.smul_apply,Matrix.smul_apply,Matrix.smul_apply,nsmul_eq_mul N,nsmul_eq_mul N,
    (Nat.cast_commute N ((N : Rational) * (r • A p q))).eq]

end
end ACSP.Inversion.Index
