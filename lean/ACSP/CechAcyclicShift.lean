import ACSP.ModuleSheafExact

/-!
# Lifting sections on the source of the finite map

Affine vanishing is used only on the source. In the short exact
sequence with flasque middle term the quotient remains acyclic
on all affines, so the same argument can be repeated.
-/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace
noncomputable section
open CategoryTheory.Abelian Limits
variable {Y : Scheme.{0}}
local instance hasExtOn (Y : Scheme.{0}) :
    HasExt.{1} (TopCat.Sheaf AddCommGrpCat.{0} Y) := HasExt.standard _

def affineAcyclic (N : Y.Modules) : Prop :=
  let _ := HasExt.standard (Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0})
  ∀ U : Y.Opens, IsAffineOpen U → ∀ n : ℕ,
    Subsingleton (Sheaf.H'.{1} ((additiveSheaf Y).obj N) (n+1) U)

variable {S : ShortComplex Y.Modules} (ex : S.ShortExact)

include ex in
theorem onto_global (h : Subsingleton (sheafCohomology S.X₁ 1)) :
    Function.Surjective (S.g.app ⊤) :=
  (wholeObject Y).onto (additive_exact ex) h

include ex in
theorem onto_affine (h : affineAcyclic S.X₁) (U : Y.Opens) (a : IsAffineOpen U) :
    Function.Surjective (S.g.app U) :=
  (openObject (X := Y) U).onto (additive_exact ex) (h U a 0)

variable [TopCat.Presheaf.IsFlasque S.X₂.presheaf]

include ex in
theorem quotient_global (n : ℕ) (h : Subsingleton (sheafCohomology S.X₁ (n+2))) :
    Subsingleton (sheafCohomology S.X₃ (n+1)) := by
  have : TopCat.Sheaf.IsFlasque ((additiveSheaf Y).obj S.X₂) := ‹_›
  let P := wholeObject Y
  exact P.shift (additive_exact ex) (n+1) (P.acyclic ((additiveSheaf Y).obj S.X₂) n) h

include ex in
theorem quotient_affine (h : affineAcyclic S.X₁) : affineAcyclic S.X₃ := by
  intro U a n
  have : TopCat.Sheaf.IsFlasque ((additiveSheaf Y).obj S.X₂) := ‹_›
  let P := openObject (X := Y) U
  exact P.shift (additive_exact ex) (n+1) (P.acyclic ((additiveSheaf Y).obj S.X₂) n) (h U a (n+1))

end
end ACSP.Inversion.ProjectivePair.Cech
