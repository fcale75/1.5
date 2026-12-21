import ACSP.IsogenyComplement
import ACSP.TracePowerRiemannRoch

/-! # The complementary index from the transported trace class and Riemann–Roch -/
namespace ACSP.Inversion.ProjectivePair.Cech
open scoped Classical
open AlgebraicGeometry CategoryTheory NumberField Module MonObj
open Hermitian Hermitian.QuaternionModel
noncomputable section
variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k]
    {X Y : Over (Spec (CommRingCat.of k))} [GrpObj X] [GrpObj Y]
    [LocallyOfFiniteType X.hom] {o : X.left} {s : X.left ⟶ X.left}
    (M : X.left.Modules) (D : Atlas X.left s o)

open LocalFrameMap Index
variable {L : X.left.Modules}

variable {F I B V : Type} [Field F] [NumberField F] [IsTotallyReal F]
    [Fintype I] [DecidableEq I] [DivisionRing B] [StarRing B] [Algebra F B]
    [AddCommGroup V] [Module B V] {H : Form B V} {σ : F →+* ℝ} {e : V} {a : F}
    {m : ℕ}

variable [IsAffineHom (Limits.pullback.diagonal (Limits.terminal.from X.left))]

/-- The relation `bundle` associates line bundles on the source to their classes.
The input from Mumford concerns all line bundles represented by this relation. -/
def ComplementPullback.of_trace
    {sig : Signature H σ e a} {b : Basis I ℚ F} {i : Fin 3 ⊕ Fin m}
    (sq : TensorSquare L M) (positive : i ≠ .inl 0)
    (f : Y ⟶ X) [IsMonHom f] [IsFinite f.left] [Etale f.left] [Surjective f.left]
    (u : Multiplicative (I × Index.Complement i → HamiltonCurve.Points k) ≃*
      (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Y))
    (localVan : affineAcyclic ((Scheme.Modules.pullback f.left).obj M))
    {R Q Pic : Type} [Ring R] [Ring Q] [AddCommGroup Pic]
    {incl : Matrix (I × Complement i) (I × Complement i) ℤ →+* R}
    (data : PowerRR incl Pic) (ρ : R →+* Q)
    (ratMap : Matrix (I × Complement i) (I × Complement i) ℚ →+* Q)
    (inj : Function.Injective ρ)
    (compat : ∀ A, ρ (incl A) = ratMap ((Int.castRingHom ℚ).mapMatrix A))
    {φ : R} {L₀ : Pic} {n c : ℕ} (hn : n ≠ 0)
    (transport : ρ φ = (n : Q) * ((2^c : ℕ) • ratMap (traceBlocks sig b i)) * (n : Q))
    (graph : data.polar L₀ = 2 • φ)
    (bundle : Y.left.Modules → Pic → Prop)
    (fourth : bundle ((Scheme.Modules.pullback f.left).obj M) (4 • L₀))
    (mumford : ∀ N C, bundle N C → ∃ P : Polynomial ℝ,
      (∀ t : ℕ, P.eval (t : ℝ) = (data.χ (t • data.principal + C) : ℝ)) ∧
      (P.eval 0 ≠ 0 → ∀ j : ℕ, j ≠ positiveRoots P → Subsingleton (sheafCohomology N j))) :
    ComplementPullback X.hom M D sig b i := by
  let P := (mumford _ _ fourth).choose
  have eval := (mumford _ _ fourth).choose_spec.1
  have van := (mumford _ _ fourth).choose_spec.2
  have degree := PowerRR.trace_degree sig b i data ρ ratMap inj compat transport graph eval
  exact ComplementPullback.of_isogeny M D sq positive f u localVan
    (fun _ => 8 * ((n : ℝ)^2 * 2^c)) (fun _ => by positivity) P degree van

end
end ACSP.Inversion.ProjectivePair.Cech
