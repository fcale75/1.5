import ACSP.IsogenyComplement
import ACSP.FullBundleRestriction

/-! # The complementary index from the full bundle on the quotient -/
namespace ACSP.Inversion.ProjectivePair.Cech
open scoped Classical
open AlgebraicGeometry CategoryTheory NumberField Module MonObj
open Hermitian Hermitian.QuaternionModel
noncomputable section
variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k]
    {X Y : Over (Spec (CommRingCat.of k))} [GrpObj X] [GrpObj Y]
    [LocallyOfFiniteType X.hom] {o : X.left} {s : X.left ⟶ X.left}
    (M : X.left.Modules) (D : Atlas X.left s o)

open LocalFrameMap Index Hermitian.QuaternionModel.Hamilton
open scoped Quaternion Matrix
open ACSP.Arithmetic.HamiltonSplit
variable {L : X.left.Modules}

variable {F I B V : Type} [Field F] [NumberField F] [IsTotallyReal F]
    [Fintype I] [DecidableEq I] [DivisionRing B] [StarRing B] [Algebra F B]
    [AddCommGroup V] [Module B V] {H : Form B V} {σ : F →+* ℝ} {e : V} {a : F}
    {m : ℕ}

variable [IsAffineHom (Limits.pullback.diagonal (Limits.terminal.from X.left))]

/-- The relation `bundle` associates line bundles on the source to their classes.
The input from Mumford concerns all line bundles represented by this relation. -/
def ComplementPullback.of_full_bundle
    {sig : Signature H σ e a} {b : Basis I ℚ F} {i : Fin 3 ⊕ Fin m}
    (sq : TensorSquare L M) (positive : i ≠ .inl 0)
    (f : Y ⟶ X) [IsMonHom f] [IsFinite f.left] [Etale f.left] [Surjective f.left]
    (u : Multiplicative (I × Index.Complement i → HamiltonCurve.Points k) ≃*
      (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Y))
    (localVan : affineAcyclic ((Scheme.Modules.pullback f.left).obj M))
    {X₀ X₁ P₀ H₀ : Type}
    [AddCommGroup X₀] [AddCommGroup X₁] [AddCommGroup P₀] [AddCommGroup H₀]
    {W : TatePower F (Fin 3 ⊕ Fin m) k ((Fin 3 ⊕ Fin m) × I)}
    {q : TateQuotient W X₀}
    {A : DualMaps F (Fin 3 ⊕ Fin m) k X₀ X₁ H₀
      (Matrix ((Fin 3 ⊕ Fin m) × I) ((Fin 3 ⊕ Fin m) × I) Rational)}
    {O : Subring (Matrix ((Fin 3 ⊕ Fin m) × I) ((Fin 3 ⊕ Fin m) × I) Rational)}
    (s₀ : PrimeTate.Integral A q (polarization b (sig.diagonal m))) (C : Picard O P₀ A.matrix)
    {R Pic : Type} [Ring R] [AddCommGroup Pic]
    {incl : Matrix (I × Complement i) (I × Complement i) ℤ →+* R}
    (data : PowerRR incl Pic)
    (ρ : R →+* Matrix (I × Complement i) (I × Complement i) Rational)
    (inj : Function.Injective ρ)
    (compat : ∀ U, ρ (incl U) =
      (algebraMap ℚ Rational).mapMatrix ((Int.castRingHom ℚ).mapMatrix U))
    (N : ℕ) (pull : P₀ →+ Pic)
    (natural : ∀ L, let g := factorColumns (complementPosition (I := I) i) N
      ρ (data.polar (pull L)) = gᴴ * A.matrix (C.hom L) * g)
    (hn : N ≠ 0)
    (bundle : Y.left.Modules → Pic → Prop)
    (fourth : bundle ((Scheme.Modules.pullback f.left).obj M) (pull (C.bundle s₀.f)))
    (mumford : ∀ N C, bundle N C → ∃ P : Polynomial ℝ,
      (∀ t : ℕ, P.eval (t : ℝ) = (data.χ (t • data.principal + C) : ℝ)) ∧
      (P.eval 0 ≠ 0 → ∀ j : ℕ, j ≠ positiveRoots P → Subsingleton (sheafCohomology N j))) :
    ComplementPullback X.hom M D sig b i := by
  let P := (mumford _ _ fourth).choose
  have eval := (mumford _ _ fourth).choose_spec.1
  have van := (mumford _ _ fourth).choose_spec.2
  have degree := PowerRR.bundle_degree sig b i s₀ C data ρ inj compat N pull natural eval
  exact ComplementPullback.of_isogeny M D sq positive f u localVan
    (fun _ => (N : ℝ)^2 * 2^(s₀.e+3)) (fun _ => by positivity) P degree van

end
end ACSP.Inversion.ProjectivePair.Cech
