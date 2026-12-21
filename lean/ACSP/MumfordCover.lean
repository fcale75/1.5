import Mathlib.AlgebraicGeometry.Morphisms.Etale
import ACSP.IsogenyIndexSection
import ACSP.LineActionDescent

/-! # Geometric inputs for arbitrary line bundles on a fixed abelian variety

The parameter T is the source of a finite étale cover of Z. The
polynomial is taken with respect to the product polarization on T.
Only vanishing away from the index and the scaling of the Euler
characteristic are required, for any line bundle with the given pullback.
-/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory LocalFrameMap Index Matrix
noncomputable section
variable {k : Type} [Field k] {T Z : Over (Spec (CommRingCat.of k))}
    {I Pic R : Type} [Fintype I] [DecidableEq I] [AddCommGroup Pic]
    [Ring R] {incl : Matrix I I ℤ →+* R}

structure MumfordCover (T Z : Over (Spec (CommRingCat.of k)))
    (D : PowerRR incl Pic) (U : Pic → T.left.Modules) where
  h : Z.left.Modules → ℕ → ℕ
  bound : ℕ
  vanish : ∀ L, locallyFreeOne L → ∀ n, h L n = 0 ↔ Subsingleton (sheafCohomology L n)
  degree : (T ⟶ Z) → ℕ
  scale : ∀ (f : T ⟶ Z), IsFinite f.left → Etale f.left → Surjective f.left →
    ∀ (L : Z.left.Modules), locallyFreeOne L → ∀ d : Pic,
    Nonempty ((Scheme.Modules.pullback f.left).obj L ≅ U d) →
    D.χ d = (degree f : ℤ) * ∑ n ∈ Finset.range bound, (-1 : ℤ)^n * (h L n : ℤ)
  polynomial : ∀ d : Pic, ∃ P : Polynomial ℝ,
    ∀ t : ℕ, P.eval (t : ℝ) = (D.χ (t • D.principal + d) : ℝ)
  index : ∀ (f : T ⟶ Z), IsFinite f.left → Etale f.left → Surjective f.left →
    ∀ (L : Z.left.Modules), locallyFreeOne L → ∀ d : Pic,
    Nonempty ((Scheme.Modules.pullback f.left).obj L ≅ U d) → ∀ P : Polynomial ℝ,
    (∀ t : ℕ, P.eval (t : ℝ) = (D.χ (t • D.principal + d) : ℝ)) →
    P.eval 0 ≠ 0 → ∀ n : ℕ, n ≠ positiveRoots P → Subsingleton (sheafCohomology L n)

def MumfordCover.restrict {D : PowerRR incl Pic} {U : Pic → T.left.Modules}
    (M : MumfordCover T Z D U) (f : T ⟶ Z)
    (cover : IsFinite f.left ∧ Etale f.left ∧ Surjective f.left)
    {P₀ : Type} [AddCommGroup P₀] (E : P₀ → Z.left.Modules)
    (line : ∀ a, locallyFreeOne (E a)) (pull : P₀ →+ Pic)
    (classes : ∀ a, Nonempty ((Scheme.Modules.pullback f.left).obj (E a) ≅ U (pull a))) :
    IsogenyIndex E D pull where
  degree := M.degree f
  h a := M.h (E a)
  bound := M.bound
  vanishes a := M.vanish _ (line a)
  euler a := M.scale f cover.1 cover.2.1 cover.2.2 _ (line a) _ (classes a)
  mumford a := by
    obtain ⟨P,eval⟩ := M.polynomial (pull a)
    exact ⟨P,eval,M.index f cover.1 cover.2.1 cover.2.2 _ (line a) _ (classes a) P eval⟩

end
end ACSP.Inversion.ProjectivePair.Cech
