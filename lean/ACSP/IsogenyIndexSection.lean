import ACSP.CechHigherComparison
import ACSP.PositiveRootIndex

/-! # From the Euler characteristic on an isogenous power to a section

The geometric inputs are stated for all classes in a family. Vanishing
away from the index is used only for positive cohomological degrees.
The Euler characteristic on the power scales by the degree of the isogeny.
-/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Index Matrix
noncomputable section
variable {Z : Scheme.{0}} {I P₀ Pic R : Type} [Fintype I] [DecidableEq I]
    [AddCommGroup P₀] [AddCommGroup Pic] [Ring R] {incl : Matrix I I ℤ →+* R}

/-- Numerical cohomology of the original bundles, and Riemann–Roch and
the index theorem after pullback to a power of the elliptic curve. -/
structure IsogenyIndex (E : P₀ → Z.Modules) (D : PowerRR incl Pic) (pull : P₀ →+ Pic) where
  degree : ℕ
  h : P₀ → ℕ → ℕ
  bound : ℕ
  vanishes : ∀ a n, h a n = 0 ↔ Subsingleton (sheafCohomology (E a) n)
  euler : ∀ a, D.χ (pull a) = (degree : ℤ) *
    ∑ n ∈ Finset.range bound, (-1 : ℤ)^n * (h a n : ℤ)
  mumford : ∀ a, ∃ P : Polynomial ℝ,
    (∀ t : ℕ, P.eval (t : ℝ) = (D.χ (t • D.principal + pull a) : ℝ)) ∧
    (P.eval 0 ≠ 0 → ∀ n : ℕ, n ≠ positiveRoots P → Subsingleton (sheafCohomology (E a) n))

variable {E : P₀ → Z.Modules} {D : PowerRR incl Pic} {pull : P₀ →+ Pic}
    (M : IsogenyIndex E D pull)

include M in
theorem IsogenyIndex.section_of_zero (a : P₀)
    (indexZero : ∀ P : Polynomial ℝ, (∀ t : ℕ, P.eval (t : ℝ) =
      (D.χ (t • D.principal + pull a) : ℝ)) → P.eval 0 ≠ 0 ∧ positiveRoots P = 0) :
    ∃ s : Γ(E a,⊤), s ≠ 0 := by
  obtain ⟨P,eval,vanish⟩ := M.mumford a
  obtain ⟨nz,ind⟩ := indexZero P eval
  by_contra! no
  have z : Subsingleton (sheafCohomology (E a) 0) := by
    let eqv := pushforwardZero (𝟙 Z) (E a)
    refine ⟨fun x y => eqv.symm.injective ?_⟩
    exact (no (eqv.symm x)).trans (no (eqv.symm y)).symm
  have all (n : ℕ) : M.h a n = 0 := by
    apply (M.vanishes a n).mpr
    by_cases hn : n = 0
    · exact hn.symm ▸ z
    · exact vanish nz n (ind.symm ▸ hn)
  apply nz
  simpa [M.euler,all] using eval 0

end
end ACSP.Inversion.ProjectivePair.Cech
