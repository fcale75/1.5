import ACSP.TraceFactorColumns

/-! # Restriction of the actual fourth power of the Poincaré pullback -/
namespace ACSP.Inversion.Index
open NumberField Matrix Module Hermitian Hermitian.QuaternionModel Hermitian.QuaternionModel.Hamilton
open scoped Quaternion Matrix
noncomputable section
variable {F I B V : Type} [Field F] [NumberField F]
    [Fintype I] [DecidableEq I] [DivisionRing B] [StarRing B] [Algebra F B]
    [AddCommGroup V] [Module B V] {H : Form B V} {σ : F →+* ℝ} {e : V} {a : F}
    {m : ℕ} (sig : Signature H σ e a) (b : Basis I ℚ F) (i : Fin 3 ⊕ Fin m)
open ACSP.Arithmetic.HamiltonSplit
variable {k X₀ X₁ P₀ H₀ : Type} [Field k] [CharP k 2] [IsAlgClosed k]
    [AddCommGroup X₀] [AddCommGroup X₁] [AddCommGroup P₀] [AddCommGroup H₀]
    {W : TatePower F (Fin 3 ⊕ Fin m) k ((Fin 3 ⊕ Fin m) × I)}
    {q : TateQuotient W X₀}
    {A : DualMaps F (Fin 3 ⊕ Fin m) k X₀ X₁ H₀
      (Matrix ((Fin 3 ⊕ Fin m) × I) ((Fin 3 ⊕ Fin m) × I) Rational)}
    {O : Subring (Matrix ((Fin 3 ⊕ Fin m) × I) ((Fin 3 ⊕ Fin m) × I) Rational)}
    (s₀ : PrimeTate.Integral A q (polarization b (sig.diagonal m))) (C : Picard O P₀ A.matrix)
variable {R Pic : Type} [Ring R] [AddCommGroup Pic]
    {incl : Matrix (I × Complement i) (I × Complement i) ℤ →+* R}
    (D : PowerRR incl Pic)
    (ρ : R →+* Matrix (I × Complement i) (I × Complement i) Rational)
    (inj : Function.Injective ρ)
    (compat : ∀ U, ρ (incl U) =
      (algebraMap ℚ Rational).mapMatrix ((Int.castRingHom ℚ).mapMatrix U))
    (N : ℕ) (pull : P₀ →+ Pic)
    (natural : ∀ L, let g := factorColumns (complementPosition (I := I) i) N
      ρ (D.polar (pull L)) = gᴴ * A.matrix (C.hom L) * g)

include inj compat natural in
theorem PowerRR.bundle_representation :
    represents incl (D.polar (pull (C.bundle s₀.f)))
      (complementaryForm sig b i (fun _ => (N : ℝ)^2 * 2^(s₀.e+3))) := by
  have tr := natural (C.bundle s₀.f)
  dsimp only at tr
  rw [s₀.bundle_matrix C,trace_pullback] at tr
  have rep := represents.by_transport inj compat tr
  rw [Nat.cast_pow,Nat.cast_ofNat,traceBlocks_scale] at rep
  exact rep

include inj compat natural in
theorem PowerRR.bundle_degree {P : Polynomial ℝ}
    (eval : ∀ t : ℕ, P.eval (t : ℝ) =
      (D.χ (t • D.principal + pull (C.bundle s₀.f)) : ℝ)) (t : ℕ) :
    (P.eval (t : ℝ))^2 = ((scalar (I × Complement i) (t : ℝ) +
      complementaryForm sig b i (fun _ => (N : ℝ)^2 * 2^(s₀.e+3))).det)^2 :=
  D.twists (PowerRR.bundle_representation sig b i s₀ C D ρ inj compat N pull natural) eval t

end
end ACSP.Inversion.Index
