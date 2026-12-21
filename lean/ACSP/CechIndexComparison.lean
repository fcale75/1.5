import ACSP.CechOddDescent
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-! # Comparing the Čech complex with sheaf cohomology upstairs -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory
noncomputable section
variable {X Y : Scheme.{0}} {o : X} {s : X ⟶ X}
    {k : Type} [Field k] (p : X ⟶ Spec (CommRingCat.of k))
    (M : X.Modules) (D : Atlas X s o)

def sheafCohomology (M : X.Modules) (n : ℕ) : Type 1 :=
  let _ := HasExt.standard (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})
  Sheaf.H.{1} (⟨M.presheaf,M.isSheaf⟩ : TopCat.Sheaf Ab X) n

variable [CharP k 2]

abbrev boundaryMap (n : ℕ) :=
  (d p M D n).codRestrict (d p M D (n+1)).ker
    (fun x => LinearMap.mem_ker.mpr (square p M D n x))

abbrev positiveCech (n : ℕ) :=
  (d p M D (n+1)).ker ⧸ (boundaryMap p M D n).range

theorem exact_of_subsingleton (n : ℕ) (h : Subsingleton (positiveCech p M D n))
    (c : group p M D (n+1)) (hc : d p M D (n+1) c = 0) :
    ∃ b, d p M D n b = c := by
  let z : (d p M D (n+1)).ker := ⟨c,LinearMap.mem_ker.mpr hc⟩
  have e : z ∈ (boundaryMap p M D n).range :=
    (Submodule.Quotient.mk_eq_zero _).mp (h.elim _ _)
  obtain ⟨b,hb⟩ := e
  exact ⟨b,congrArg Subtype.val hb⟩

abbrev directImage (f : Y ⟶ X) := (Scheme.Modules.pushforward f).obj
    ((Scheme.Modules.pullback f).obj M)

/-- Comparison on an affine cover pulled back along a finite morphism.
Only the injective direction of the comparison is needed. -/
def FiniteComparison (f : Y ⟶ X) : Prop :=
  let N := (Scheme.Modules.pullback f).obj M
  let P := directImage M f
  Nonempty (Γ(P,⊤) ↪ sheafCohomology N 0) ∧
    ∀ n, Nonempty (positiveCech p P D n ↪ sheafCohomology N (n+1))

theorem directImage_index {f : Y ⟶ X} (comparison : FiniteComparison p M D f)
    (vanish : ∀ n : ℕ, n ≠ 1 → Subsingleton (sheafCohomology
      ((Scheme.Modules.pullback f).obj M) n)) : indexOne p (directImage M f) D := by
  obtain ⟨⟨e⟩,coh⟩ := comparison
  refine ⟨⟨fun x y => e.injective ((vanish 0 (by decide)).elim _ _)⟩,?_⟩
  intro n
  obtain ⟨t⟩ := coh (n+1)
  apply exact_of_subsingleton
  exact ⟨fun x y => t.injective ((vanish (n+2) (by omega)).elim _ _)⟩

end
end ACSP.Inversion.ProjectivePair.Cech
