import ACSP.CechCoverComparison
import ACSP.EtaleComplement

/-! # The complementary index calculation assuming affine vanishing -/
namespace ACSP.Inversion.ProjectivePair.Cech
open scoped Classical
open AlgebraicGeometry CategoryTheory NumberField Module
open Hermitian Hermitian.QuaternionModel
noncomputable section
variable {X : Scheme.{0}} {o : X} {s : X ⟶ X}
    {k : Type} [Field k] [CharP k 2] (p : X ⟶ Spec (CommRingCat.of k))
    (M : X.Modules) (D : Atlas X s o)

open LocalFrameMap
variable {L : X.Modules}

variable {F I B V : Type} [Field F] [NumberField F] [IsTotallyReal F]
    [Fintype I] [DecidableEq I] [DivisionRing B] [StarRing B] [Algebra F B]
    [AddCommGroup V] [Module B V] {H : Form B V} {σ : F →+* ℝ} {e : V} {a : F}
    {m : ℕ}

variable [IsAffineHom (Limits.pullback.diagonal (Limits.terminal.from X))]

def ComplementPullback.of_acyclic
    {sig : Signature H σ e a} {b : Basis I ℚ F} {i : Fin 3 ⊕ Fin m}
    (sq : TensorSquare L M) (positive : i ≠ .inl 0)
    {Y : Scheme.{0}} (f : Y ⟶ X) [IsFinite f] [Etale f] [Surjective f]
    (G : AddSubgroup (I × Index.Complement i → HamiltonCurve.Points k))
    [Fintype (Multiplicative G)] (T : Translations f (Multiplicative G))
    (localVan : affineAcyclic ((Scheme.Modules.pullback f).obj M))
    (scale : Index.Complement i → ℝ) (pos : ∀ j, 0 < scale j)
    (euler : Polynomial ℝ)
    (degree : ∀ n : ℕ, (euler.eval (n : ℝ))^2 =
      ((Matrix.scalar (I × Index.Complement i) (n : ℝ) + Index.complementaryForm sig b i scale).det)^2)
    (mumford : euler.eval 0 ≠ 0 → ∀ n : ℕ, n ≠ Index.positiveRoots euler →
      Subsingleton (sheafCohomology ((Scheme.Modules.pullback f).obj M) n)) :
    ComplementPullback p M D sig b i :=
  ComplementPullback.of_etale p M D sq positive f G T
    (compare_finite p D f M localVan).higher scale pos euler degree mumford

end
end ACSP.Inversion.ProjectivePair.Cech
