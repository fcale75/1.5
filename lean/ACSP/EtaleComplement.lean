import ACSP.DeckLineBundle
import ACSP.ComplementPullback
import ACSP.TensorSquareOrigin

/-! # The complementary factor of Theorem A over a finite étale quotient -/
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

theorem TensorSquare.free_square {M : X.Modules} (t : TensorSquare L M) :
    locallyFreeOne M := by
  intro x
  obtain ⟨U,mem,e,frame⟩ := t.frames x
  refine ⟨U,mem,t.mul U e e,fun V h => ?_⟩
  unfold LocalFrameMap.res
  rw [t.res]
  exact (frame V h).2

variable {F I B V : Type} [Field F] [NumberField F] [IsTotallyReal F]
    [Fintype I] [DecidableEq I] [DivisionRing B] [StarRing B] [Algebra F B]
    [AddCommGroup V] [Module B V] {H : Form B V} {σ : F →+* ℝ} {e : V} {a : F}
    {m : ℕ}

def ComplementPullback.of_etale
    {sig : Signature H σ e a} {b : Basis I ℚ F} {i : Fin 3 ⊕ Fin m}
    (sq : TensorSquare L M) (positive : i ≠ .inl 0)
    {Y : Scheme.{0}} (f : Y ⟶ X) [IsFinite f] [Etale f] [Surjective f]
    (G : AddSubgroup (I × Index.Complement i → HamiltonCurve.Points k))
    [Fintype (Multiplicative G)] (T : Translations f (Multiplicative G))
    (comparison : HigherComparison p M D f)
    (scale : Index.Complement i → ℝ) (pos : ∀ j, 0 < scale j)
    (euler : Polynomial ℝ)
    (degree : ∀ n : ℕ, (euler.eval (n : ℝ))^2 =
      ((Matrix.scalar (I × Index.Complement i) (n : ℝ) + Index.complementaryForm sig b i scale).det)^2)
    (mumford : euler.eval 0 ≠ 0 → ∀ n : ℕ, n ≠ Index.positiveRoots euler →
      Subsingleton (sheafCohomology ((Scheme.Modules.pullback f).obj M) n)) :
    ComplementPullback p M D sig b i where
  positive := positive
  source := Y
  f := f
  finite := inferInstance
  translations := G
  invariants := T.invariants p sq.free_square
  comparison := comparison
  scale := scale
  pos := pos
  euler := euler
  degree := degree
  mumford := mumford

end
end ACSP.Inversion.ProjectivePair.Cech
