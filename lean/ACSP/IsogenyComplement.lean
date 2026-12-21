import ACSP.AcyclicComplement
import ACSP.DeckFiniteKernel

/-! # The complementary factor from an isogeny of group schemes -/
namespace ACSP.Inversion.ProjectivePair.Cech
open scoped Classical
open AlgebraicGeometry CategoryTheory NumberField Module MonObj
open Hermitian Hermitian.QuaternionModel
noncomputable section
variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k]
    {X Y : Over (Spec (CommRingCat.of k))} [GrpObj X] [GrpObj Y]
    [LocallyOfFiniteType X.hom] {o : X.left} {s : X.left ⟶ X.left}
    (M : X.left.Modules) (D : Atlas X.left s o)

open LocalFrameMap
variable {L : X.left.Modules}

variable {F I B V : Type} [Field F] [NumberField F] [IsTotallyReal F]
    [Fintype I] [DecidableEq I] [DivisionRing B] [StarRing B] [Algebra F B]
    [AddCommGroup V] [Module B V] {H : Form B V} {σ : F →+* ℝ} {e : V} {a : F}
    {m : ℕ}

variable [IsAffineHom (Limits.pullback.diagonal (Limits.terminal.from X.left))]

def ComplementPullback.of_isogeny
    {sig : Signature H σ e a} {b : Basis I ℚ F} {i : Fin 3 ⊕ Fin m}
    (sq : TensorSquare L M) (positive : i ≠ .inl 0)
    (f : Y ⟶ X) [IsMonHom f] [IsFinite f.left] [Etale f.left] [Surjective f.left]
    (u : Multiplicative (I × Index.Complement i → HamiltonCurve.Points k) ≃*
      (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Y))
    (localVan : affineAcyclic ((Scheme.Modules.pullback f.left).obj M))
    (scale : Index.Complement i → ℝ) (pos : ∀ j, 0 < scale j)
    (euler : Polynomial ℝ)
    (degree : ∀ n : ℕ, (euler.eval (n : ℝ))^2 =
      ((Matrix.scalar (I × Index.Complement i) (n : ℝ) + Index.complementaryForm sig b i scale).det)^2)
    (mumford : euler.eval 0 ≠ 0 → ∀ n : ℕ, n ≠ Index.positiveRoots euler →
      Subsingleton (sheafCohomology ((Scheme.Modules.pullback f.left).obj M) n)) :
    ComplementPullback X.hom M D sig b i := by
  have := finite_pointKernel f u
  let _ := Fintype.ofFinite (Multiplicative (pointKernel f u))
  exact ComplementPullback.of_acyclic X.hom M D sq positive f.left (pointKernel f u)
    (Translations.of_kernel f (pointInclusion f u) (pointInclusion_range f u))
    localVan scale pos euler degree mumford

end
end ACSP.Inversion.ProjectivePair.Cech
