import ACSP.TraceSingleFactor

/-! # Index zero for the Poincaré class on the positive factor -/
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
    {incl : Matrix I I ℤ →+* R}
    (D : PowerRR incl Pic)
    (ρ : R →+* Matrix I I Rational)
    (inj : Function.Injective ρ)
    (compat : ∀ U, ρ (incl U) =
      (algebraMap ℚ Rational).mapMatrix ((Int.castRingHom ℚ).mapMatrix U))
    (N : ℕ) (pull : P₀ →+ Pic)
    (natural : ∀ L, let g := factorColumns (fun j : I => (i,j)) N
      ρ (D.polar (pull L)) = gᴴ * A.matrix (C.hom L) * g)


include inj compat natural in
theorem PowerRR.root_representation :
    represents incl (D.polar (pull (C.poincare s₀.f)))
      (((N : ℝ)^2 * 2^(s₀.e+1)) • form b (sig.diagonal m i).val) := by
  have tr := natural (C.poincare s₀.f)
  dsimp only at tr
  have mat : A.matrix (C.hom (C.poincare s₀.f)) =
      (2^(s₀.e+1) : ℕ) • polarization b (sig.diagonal m) := by
    rw [C.twice s₀.f b (sig.diagonal m) s₀.e s₀.matrix,map_nsmul,s₀.matrix,pow_succ',mul_smul]
  rw [mat,traceSingle_pullback] at tr
  have rep := represents.by_transport inj compat tr
  rw [Nat.cast_pow,Nat.cast_ofNat,traceSingle_real] at rep
  exact rep

include inj compat natural in
theorem PowerRR.root_index [IsTotallyReal F] (hi : i ≠ .inl 0) (hn : 0 < N)
    {P : Polynomial ℝ} (eval : ∀ t : ℕ, P.eval (t : ℝ) =
      (D.χ (t • D.principal + pull (C.poincare s₀.f)) : ℝ)) :
    P.eval 0 ≠ 0 ∧ positiveRoots P = 0 := by
  have rr := D.twists (PowerRR.root_representation sig b i s₀ C D ρ inj compat N pull natural) eval
  have hr : 0 < (N : ℝ)^2 * 2^(s₀.e+1) := by positivity
  have pos (τ : F →+* ℝ) : 0 < τ (sig.diagonal m i).val := by
    rw [Signature.diagonal,positive_entries _ _ _ hi,Units.val_one,map_one]
    exact one_pos
  constructor
  · have h := rr 0
    rw [Nat.cast_zero,map_zero,zero_add,det_smul] at h
    intro z
    rw [z,zero_pow (by decide)] at h
    exact pow_ne_zero 2 (mul_ne_zero (pow_ne_zero _ hr.ne') (det_form_ne b _)) h.symm
  · apply zero b pos P hr one_ne_zero
    intro n
    rw [one_mul,rr]

end
end ACSP.Inversion.Index
