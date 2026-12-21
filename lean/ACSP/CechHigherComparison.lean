import ACSP.CechIndexComparison

/-! # Only comparison in degrees at least two is needed for the index -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory
noncomputable section
variable {X Y : Scheme.{0}} {o : X} {s : X ⟶ X}
    {k : Type} [Field k] (p : X ⟶ Spec (CommRingCat.of k))
    (M : X.Modules) (D : Atlas X s o)

/-- Sections of the pushforward over the whole space are H⁰ on the source. -/
def pushforwardZero (f : Y ⟶ X) (N : Y.Modules) :
    Γ((Scheme.Modules.pushforward f).obj N,⊤) ≃ sheafCohomology N 0 := by
  let _ := HasExt.standard (Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0})
  let S : TopCat.Sheaf Ab Y := ⟨N.presheaf,N.isSheaf⟩
  exact (Sheaf.H.equiv₀.{1} S Limits.isTerminalTop).symm.toEquiv

variable [CharP k 2]

def HigherComparison (f : Y ⟶ X) : Prop :=
  ∀ n : ℕ, Nonempty (positiveCech p (directImage M f) D (n+1) ↪
    sheafCohomology ((Scheme.Modules.pullback f).obj M) (n+2))

theorem FiniteComparison.higher {f : Y ⟶ X} (h : FiniteComparison p M D f) :
    HigherComparison p M D f := fun n => h.2 (n+1)

theorem higher_index {f : Y ⟶ X} (comparison : HigherComparison p M D f)
    (vanish : ∀ n : ℕ, n ≠ 1 → Subsingleton (sheafCohomology
      ((Scheme.Modules.pullback f).obj M) n)) : indexOne p (directImage M f) D := by
  let e := pushforwardZero f ((Scheme.Modules.pullback f).obj M)
  refine ⟨⟨fun x y => e.injective ((vanish 0 (by decide)).elim _ _)⟩,?_⟩
  intro n
  obtain ⟨t⟩ := comparison n
  apply exact_of_subsingleton
  exact ⟨fun x y => t.injective ((vanish (n+2) (by omega)).elim _ _)⟩

end
end ACSP.Inversion.ProjectivePair.Cech
