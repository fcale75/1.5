import ACSP.IsogenyIndexSection

/-! # Effectivity of the Poincaré class on the positive factor -/
namespace ACSP.Inversion.ProjectivePair.Cech
open Index AlgebraicGeometry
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

/-- The pullback on Picard groups for the isogeny from the selected
power, its description in matrix coordinates, and the general index data. -/
structure FactorIndex (i : Fin 3 ⊕ Fin m) (N : ℕ) (C : Picard O P₀ A.matrix)
    {Z : Scheme.{0}} (E : P₀ → Z.Modules) where
  R : Type
  Pic : Type
  [ringR : Ring R]
  [groupPic : AddCommGroup Pic]
  incl : Matrix I I ℤ →+* R
  data : PowerRR incl Pic
  ρ : R →+* Matrix I I Rational
  inj : Function.Injective ρ
  compat : ∀ T, ρ (incl T) =
    (algebraMap ℚ Rational).mapMatrix ((Int.castRingHom ℚ).mapMatrix T)
  pull : P₀ →+ Pic
  natural : ∀ L, let g := factorColumns (fun j : I => (i,j)) N
    ρ (data.polar (pull L)) = gᴴ * A.matrix (C.hom L) * g
  cohomology : IsogenyIndex E data pull

attribute [local instance] FactorIndex.ringR FactorIndex.groupPic

theorem FactorIndex.effective [IsTotallyReal F] {Z : Scheme.{0}} {E : P₀ → Z.Modules}
    {N : ℕ} (hi : i ≠ .inl 0) (hn : 0 < N) (G : FactorIndex i N C E) :
    ∃ s : Γ(E (C.poincare s₀.f),⊤), s ≠ 0 := by
  apply G.cohomology.section_of_zero
  intro P eval
  exact PowerRR.root_index sig b i s₀ C G.data G.ρ G.inj G.compat N G.pull G.natural hi hn eval

end
end ACSP.Inversion.ProjectivePair.Cech
