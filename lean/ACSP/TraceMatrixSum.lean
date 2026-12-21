import ACSP.TateReturnColumn

/-! # Summing coordinate maps with the coefficients of the trace form -/
namespace ACSP.Arithmetic.HamiltonSplit.PrimeTate
open Hermitian Hermitian.QuaternionModel Hermitian.QuaternionModel.Hamilton
open Matrix Module NumberField Sp.Parameter
open scoped Quaternion Matrix
noncomputable section
variable {F I J : Type} [Field F] [NumberField F] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (b : Basis J ℚ F) (d : I → Fˣ)

def TraceEntries (n : ℕ) (z : I → J → J → ℤ) : Prop :=
  ∀ i j l, (z i j l : ℚ) = n • Algebra.trace ℚ F ((d i).val * b j * b l)

omit [DecidableEq J] in
theorem trace_entries : ∃ n : ℕ, n ≠ 0 ∧ ∃ z, TraceEntries b d n z := by
  obtain ⟨n,h,z,e⟩ := LineTate.matrix_denominator (fun p q : I × J =>
    Algebra.trace ℚ F (value b d p q))
  exact ⟨n,h,fun i j l => z (i,j) (i,l),fun i j l => by
    simpa only [value,ite_true] using e (i,j) (i,l)⟩

variable {n : ℕ} {z : I → J → J → ℤ} {b d}
local notation "Mat" => Matrix (I × J) (I × J) Rational

theorem TraceEntries.matrix (hz : TraceEntries b d n z) :
    (∑ i, ∑ j, ∑ l, z i j l • (Matrix.single (i,l) (i,j) 1 : Mat)) =
      n • polarization b d := by
  ext ⟨i,l⟩ ⟨a,j⟩ : 1
  simp only [Matrix.sum_apply,Matrix.smul_apply,Matrix.single_apply,Prod.mk.injEq,
    polarization,of_apply,value]
  by_cases e : i = a
  · subst a
    have v := congrArg (algebraMap ℚ Rational) (hz i j l)
    rw [map_intCast,map_nsmul,show (d i).val * b j * b l = (d i).val * b l * b j by ring] at v
    simpa [ite_and, zsmul_eq_mul] using v
  simp [ite_and,e]

theorem TraceEntries.hom {H : Type} [AddCommGroup H] (hz : TraceEntries b d n z)
    (m : ℕ) (a : H →+ Mat) (f : I × J → I × J → H)
    (h : ∀ r s, a (f r s) = m • (Matrix.single s r 1 : Mat)) :
    a (∑ i, ∑ j, ∑ l, z i j l • f (i,j) (i,l)) = (m*n) • polarization b d := by
  rw [mul_smul,← hz.matrix]
  simp only [map_sum,map_zsmul,h,Finset.smul_sum,smul_comm (M := ℤ) (N := ℕ)]

end
end ACSP.Arithmetic.HamiltonSplit.PrimeTate
