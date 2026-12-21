import ACSP.FullTraceColumns

/-! # Index one for every positive power on the full elliptic power -/
namespace ACSP.Inversion.Index
open NumberField Matrix Module Hermitian Hermitian.QuaternionModel Hermitian.QuaternionModel.Hamilton
open scoped Quaternion Matrix
noncomputable section
variable {F I B V : Type} [Field F] [NumberField F]
    [Fintype I] [DecidableEq I] [DivisionRing B] [StarRing B] [Algebra F B]
    [AddCommGroup V] [Module B V] {H : Form B V} {σ : F →+* ℝ} {e : V} {a : F}
    {m : ℕ} (sig : Signature H σ e a) (b : Basis I ℚ F)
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
    {incl : Matrix (I × (Fin 3 ⊕ Fin m)) (I × (Fin 3 ⊕ Fin m)) ℤ →+* R}
    (D : PowerRR incl Pic)
    (ρ : R →+* Matrix (I × (Fin 3 ⊕ Fin m)) (I × (Fin 3 ⊕ Fin m)) Rational)
    (inj : Function.Injective ρ)
    (compat : ∀ U, ρ (incl U) =
      (algebraMap ℚ Rational).mapMatrix ((Int.castRingHom ℚ).mapMatrix U))
    (N : ℕ) (pull : P₀ →+ Pic)
    (natural : ∀ L, let g := factorColumns (Prod.swap (α := I) (β := (Fin 3 ⊕ Fin m))) N
      ρ (D.polar (pull L)) = gᴴ * A.matrix (C.hom L) * g)

include inj compat natural in
theorem PowerRR.full_representation :
    represents incl (D.polar (pull (C.bundle s₀.f)))
      (((N : ℝ)^2 * 2^(s₀.e+3)) • (Rat.castHom ℝ).mapMatrix (fullTrace sig b)) := by
  have tr := natural (C.bundle s₀.f)
  dsimp only at tr
  rw [s₀.bundle_matrix C,fullTrace_pullback] at tr
  have rep := represents.by_transport inj compat tr
  rw [Nat.cast_pow,Nat.cast_ofNat] at rep
  exact rep

include inj compat natural in
theorem PowerRR.full_index [IsTotallyReal F] (hn : 0 < N) (r : ℕ) (hr : 0 < r)
    {P : Polynomial ℝ} (eval : ∀ t : ℕ, P.eval (t : ℝ) =
      (D.χ (t • D.principal + pull (r • C.bundle s₀.f)) : ℝ)) :
    P.eval 0 ≠ 0 ∧ positiveRoots P = 1 := by
  have rep := (PowerRR.full_representation sig b s₀ C D ρ inj compat N pull natural).scale r
  rw [← map_nsmul,← map_nsmul,smul_smul,fullTrace_real] at rep
  refine block_index b (sig.diagonal m) (.inl 0) σ sig.2.1 sig.other ?_
    (fun _ => (r : ℝ) * ((N : ℝ)^2 * 2^(s₀.e+3))) (fun _ => by positivity)
    P (D.twists rep eval)
  intro j hj τ
  rw [Signature.diagonal,positive_entries _ _ _ hj,Units.val_one,map_one]
  exact one_pos

end
end ACSP.Inversion.Index
