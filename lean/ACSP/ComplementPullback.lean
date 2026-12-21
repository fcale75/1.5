import ACSP.BlockTraceIndex
import ACSP.CechHigherComparison
import ACSP.HamiltonCurve
import Mathlib.GroupTheory.Perm.Cycle.Type

/-! # Index one for the complementary factor in Theorem A -/
namespace ACSP.Inversion.ProjectivePair.Cech
open scoped Classical
open AlgebraicGeometry CategoryTheory NumberField Module
open Hermitian Hermitian.QuaternionModel
noncomputable section
variable {X : Scheme.{0}} {o : X} {s : X ⟶ X}
    {k : Type} [Field k] [CharP k 2] (p : X ⟶ Spec (CommRingCat.of k))
    (M : X.Modules) (D : Atlas X s o)

theorem odd_translations {J : Type} (G : AddSubgroup (J → HamiltonCurve.Points k))
    [Fintype (Multiplicative G)] : Odd (Fintype.card (Multiplicative G)) := by
  apply Nat.not_even_iff_odd.mp
  intro even
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card 2 (even_iff_two_dvd.mp even)
  have h : x ^ 2 = 1 := hx ▸ pow_orderOf_eq_one x
  rw [pow_two] at h
  have z : x = 1 := by
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    funext j
    exact HamiltonCurve.two _ (congrArg (fun t : Multiplicative G => t.toAdd.val j) h)
  rw [z,orderOf_one] at hx
  contradiction

variable {F I B V : Type} [Field F] [NumberField F] [IsTotallyReal F]
    [Fintype I] [DecidableEq I] [DivisionRing B] [StarRing B] [Algebra F B]
    [AddCommGroup V] [Module B V] {H : Form B V} {σ : F →+* ℝ} {e : V} {a : F}
    {m : ℕ}

/-- The geometric inputs on the source of the finite quotient. The
polynomial is for the pullback with the product principal polarization.
The last field is Mumford's index theorem on that source. -/
structure ComplementPullback (sig : Signature H σ e a) (b : Basis I ℚ F)
    (i : Fin 3 ⊕ Fin m) where
  positive : i ≠ .inl 0
  source : Scheme.{0}
  f : source ⟶ X
  finite : IsFinite f
  translations : AddSubgroup (I × Index.Complement i → HamiltonCurve.Points k)
  [size : Fintype (Multiplicative translations)]
  invariants : InvariantSections p M (directImage M f) (Multiplicative translations)
  comparison : HigherComparison p M D f
  scale : Index.Complement i → ℝ
  pos : ∀ j, 0 < scale j
  euler : Polynomial ℝ
  degree : ∀ n : ℕ, (euler.eval (n : ℝ))^2 =
    ((Matrix.scalar (I × Index.Complement i) (n : ℝ) + Index.complementaryForm sig b i scale).det)^2
  mumford : euler.eval 0 ≠ 0 → ∀ n : ℕ, n ≠ Index.positiveRoots euler →
    Subsingleton (sheafCohomology ((Scheme.Modules.pullback f).obj M) n)

variable {p M D} {sig : Signature H σ e a} {b : Basis I ℚ F} {i : Fin 3 ⊕ Fin m}

theorem ComplementPullback.index (A : ComplementPullback p M D sig b i) :
    indexOne p M D := by
  let _ := A.size
  obtain ⟨ne,count⟩ := Index.complement_index sig b i A.positive A.scale A.pos A.euler A.degree
  have van := A.mumford ne
  rw [count] at van
  exact A.invariants.index_downstairs D (odd_translations A.translations)
    (higher_index p M D A.comparison van)

end
end ACSP.Inversion.ProjectivePair.Cech
