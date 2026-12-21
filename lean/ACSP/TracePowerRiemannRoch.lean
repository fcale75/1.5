import ACSP.RationalPowerDegree

/-! # The trace homomorphism on the complementary power of E -/
namespace ACSP.Inversion.Index
open NumberField Matrix Module Hermitian Hermitian.QuaternionModel
noncomputable section
variable {F I B V : Type} [Field F] [NumberField F]
    [Fintype I] [DecidableEq I] [DivisionRing B] [StarRing B] [Algebra F B]
    [AddCommGroup V] [Module B V] {H : Form B V} {σ : F →+* ℝ} {e : V} {a : F}
    {m : ℕ} (sig : Signature H σ e a) (b : Basis I ℚ F) (i : Fin 3 ⊕ Fin m)

def traceBlocks : Matrix (I × Complement i) (I × Complement i) ℚ :=
  blockDiagonal fun j : Complement i =>
    Matrix.of fun u v => Algebra.trace ℚ F ((sig.diagonal m j.val).val * b u * b v)

theorem traceBlocks_scale (r : ℝ) :
    r • (Rat.castHom ℝ).mapMatrix (traceBlocks sig b i) =
      complementaryForm sig b i (fun _ => r) := by
  ext ⟨u,j⟩ ⟨v,l⟩
  by_cases h : j = l
  · subst l
    simp [traceBlocks,complementaryForm,form]
  · simp [traceBlocks,complementaryForm,blockDiagonal_apply,h]

variable {R Q Pic : Type} [Ring R] [Ring Q] [AddCommGroup Pic]
    {ι : Matrix (I × Complement i) (I × Complement i) ℤ →+* R}
    (D : PowerRR ι Pic) (ρ : R →+* Q)
    (η : Matrix (I × Complement i) (I × Complement i) ℚ →+* Q)
    (inj : Function.Injective ρ)
    (compat : ∀ A, ρ (ι A) = η ((Int.castRingHom ℚ).mapMatrix A))
    {φ : R} {L : Pic} {n c : ℕ}
    (transport : ρ φ = (n : Q) * ((2^c : ℕ) • η (traceBlocks sig b i)) * (n : Q))
    (graph : D.polar L = 2 • φ)

include inj compat transport graph in
theorem PowerRR.trace_degree {P : Polynomial ℝ}
    (eval : ∀ t : ℕ, P.eval (t : ℝ) = (D.χ (t • D.principal + 4 • L) : ℝ)) (t : ℕ) :
    (P.eval (t : ℝ))^2 =
      ((scalar (I × Complement i) (t : ℝ) +
        complementaryForm sig b i (fun _ => 8 * ((n : ℝ)^2 * 2^c))).det)^2 := by
  have rep := D.fourth_poincare (represents.by_transport inj compat transport) graph
  rw [smul_smul,Nat.cast_pow,Nat.cast_ofNat,traceBlocks_scale] at rep
  exact D.twists rep eval t

end
end ACSP.Inversion.Index
