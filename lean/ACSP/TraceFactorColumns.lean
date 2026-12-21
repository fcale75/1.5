import ACSP.TracePowerRiemannRoch
import ACSP.HamiltonBundlePairing

/-! # Restricting the full rational polarization to the complementary power -/
namespace ACSP.Inversion.Index
open NumberField Matrix Module Hermitian Hermitian.QuaternionModel Hermitian.QuaternionModel.Hamilton
open scoped Quaternion Matrix
noncomputable section

variable {U J : Type} [Fintype U] [DecidableEq U]

/-- In the rational coordinates of the quotient, the map from the selected
factors of the original power is the inclusion multiplied by N. -/
def factorColumns (ι : J → U) (N : ℕ) : Matrix U J Rational :=
  Matrix.of fun x j => if x = ι j then (N : Rational) else 0

theorem column_restriction (ι : J → U) (N : ℕ) (M : Matrix U U Rational) (j l : J) :
    ((factorColumns ι N)ᴴ * M * factorColumns ι N) j l =
      (N : Rational) * M (ι j) (ι l) * (N : Rational) := by
  simp [Matrix.mul_apply,conjTranspose_apply,factorColumns,apply_ite star,ite_mul,mul_ite]

variable {F I B V : Type} [Field F] [NumberField F]
    [Fintype I] [DecidableEq I] [DivisionRing B] [StarRing B] [Algebra F B]
    [AddCommGroup V] [Module B V] {H : Form B V} {σ : F →+* ℝ} {e : V} {a : F}
    {m : ℕ} (sig : Signature H σ e a) (b : Basis I ℚ F) (i : Fin 3 ⊕ Fin m)

def complementPosition (i : Fin 3 ⊕ Fin m) (x : I × Complement i) : (Fin 3 ⊕ Fin m) × I :=
  (x.2.val,x.1)

omit [Fintype I] [DecidableEq I] in
theorem complement_injective : Function.Injective (complementPosition (I := I) i) := by
  rintro ⟨x,j⟩ ⟨y,l⟩ h
  exact Prod.ext (congrArg Prod.snd h) (Subtype.ext (congrArg Prod.fst h))

theorem trace_restriction (p q : I × Complement i) :
    polarization b (sig.diagonal m) (complementPosition i p) (complementPosition i q) =
      (algebraMap ℚ Rational).mapMatrix (traceBlocks sig b i) p q := by
  obtain ⟨u,j⟩ := p
  obtain ⟨v,l⟩ := q
  by_cases h : j = l
  · subst l
    simp [polarization,value,complementPosition,traceBlocks]
  · have ne : j.val ≠ l.val := fun e => h (Subtype.ext e)
    simp [polarization,value,complementPosition,traceBlocks,ne,blockDiagonal_apply,h]

theorem trace_pullback (N r : ℕ) :
    let g := factorColumns (complementPosition (I := I) i) N
    let A := (algebraMap ℚ Rational).mapMatrix (traceBlocks sig b i)
    gᴴ * (r • polarization b (sig.diagonal m)) * g =
      (N : Matrix (I × Complement i) (I × Complement i) Rational) * (r • A) *
        (N : Matrix (I × Complement i) (I × Complement i) Rational) := by
  intro g A
  rw [← (Nat.cast_commute N ((N : Matrix (I × Complement i) (I × Complement i) Rational) * (r • A))).eq,
    ← nsmul_eq_mul, ← nsmul_eq_mul]
  ext p q : 1
  rw [column_restriction,Matrix.smul_apply,trace_restriction]
  rw [Matrix.smul_apply,Matrix.smul_apply,Matrix.smul_apply,nsmul_eq_mul N,nsmul_eq_mul N,
    (Nat.cast_commute N ((N : Rational) * (r • A p q))).eq]

end
end ACSP.Inversion.Index
