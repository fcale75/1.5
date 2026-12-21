import ACSP.TraceFactorColumns

/-! # The full polarization in coordinates grouped by Hermitian basis vector -/
namespace ACSP.Inversion.Index
open NumberField Matrix Module Hermitian Hermitian.QuaternionModel Hermitian.QuaternionModel.Hamilton
open scoped Quaternion Matrix
noncomputable section

variable {F I B V : Type} [Field F] [NumberField F]
    [Fintype I] [DecidableEq I] [DivisionRing B] [StarRing B] [Algebra F B]
    [AddCommGroup V] [Module B V] {H : Form B V} {σ : F →+* ℝ} {e : V} {a : F}
    {m : ℕ} (sig : Signature H σ e a) (b : Basis I ℚ F)

local notation "J" => Fin 3 ⊕ Fin m

/-- The elliptic power is indexed with the field basis first, so that
the matrix is a block diagonal matrix of trace pairings. -/
def fullTrace : Matrix (I × (J)) (I × (J)) ℚ :=
  blockDiagonal fun j : J =>
    Matrix.of fun u v => Algebra.trace ℚ F ((sig.diagonal m j).val * b u * b v)

theorem fullTrace_real (r : ℝ) :
    r • (Rat.castHom ℝ).mapMatrix (fullTrace sig b) =
      blockDiagonal (fun j : J => r • form b (sig.diagonal m j).val) := by
  ext ⟨u,j⟩ ⟨v,l⟩
  by_cases h : j = l
  · subst l
    simp [fullTrace,form]
  · simp [fullTrace,blockDiagonal_apply,h]

theorem fullTrace_entry (p q : I × (J)) :
    polarization b (sig.diagonal m) p.swap q.swap =
      (algebraMap ℚ Rational).mapMatrix (fullTrace sig b) p q := by
  obtain ⟨u,j⟩ := p
  obtain ⟨v,l⟩ := q
  by_cases h : j = l
  · subst l
    simp [polarization,value,fullTrace]
  · simp [polarization,value,fullTrace,blockDiagonal_apply,h]

theorem fullTrace_pullback (N r : ℕ) :
    let g := factorColumns (Prod.swap (α := I) (β := (J))) N
    let A := (algebraMap ℚ Rational).mapMatrix (fullTrace sig b)
    gᴴ * (r • polarization b (sig.diagonal m)) * g =
      (N : Matrix (I × (J)) (I × (J)) Rational) * (r • A) *
        (N : Matrix (I × (J)) (I × (J)) Rational) := by
  intro g A
  rw [← (Nat.cast_commute N ((N : Matrix (I × (J)) (I × (J)) Rational) * (r • A))).eq,
    ← nsmul_eq_mul, ← nsmul_eq_mul]
  ext p q : 1
  rw [column_restriction,Matrix.smul_apply,fullTrace_entry]
  rw [Matrix.smul_apply,Matrix.smul_apply,Matrix.smul_apply,nsmul_eq_mul N,nsmul_eq_mul N,
    (Nat.cast_commute N ((N : Rational) * (r • A p q))).eq]

end
end ACSP.Inversion.Index
