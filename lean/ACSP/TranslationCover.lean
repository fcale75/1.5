import ACSP.AffineTranslationSections
import ACSP.LocalTranslationDescent

/-! # Gluing translation-invariant sections over a finite quotient -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory
noncomputable section
variable {X : Scheme.{0}} {M P : X.Modules} {G : Type} [Group G]
    {k : Type} [Field k] (p : X ⟶ Spec (CommRingCat.of k))

structure TranslationCover (M P : X.Modules) (G : Type) [Group G] where
  pull : M ⟶ P
  act : G → (P ⟶ P)
  comp : ∀ g h, act h ≫ act g = act (g*h)
  fixed : ∀ g, pull ≫ act g = pull
  chart : ∀ U : X.Opens, IsAffineOpen U → Nonempty (TranslationChart pull act U)

variable (T : TranslationCover M P G)

theorem TranslationCover.injective (U : X.Opens) :
    Function.Injective (onSections p T.pull U) := by
  intro x y e
  let F : TopCat.Sheaf Ab X := ⟨M.presheaf,M.isSheaf⟩
  apply F.eq_of_locally_eq' (fun i : affineInside U => i.val) U
    (fun i => homOfLE i.property.1) (inside_covers U) x y
  intro i
  obtain ⟨B⟩ := T.chart i.val i.property.2
  apply B.injective
  exact (onSections_restrict p T.pull i.property.1 x).trans
    ((congrArg (restrict p P i.property.1) e).trans (onSections_restrict p T.pull i.property.1 y).symm)

variable [Fintype G]

def TranslationCover.descent : LocalDescent M P G where
  pull := T.pull
  act := T.act
  comp := T.comp
  fixed := T.fixed
  chart := IsAffineOpen
  basis := by
    intro U x hx
    obtain ⟨V,hV⟩ := TopologicalSpace.Opens.mem_iSup.mp (inside_covers U hx)
    exact ⟨V.val,V.property.1,V.property.2,hV⟩
  faithful := fun U aff => (T.chart U aff).some.injective
  lift := fun U aff => (T.chart U aff).some.lift

theorem TranslationCover.descend (U : X.Opens) (x : Sections p P U)
    (fixed : ∀ g, onSections p (T.act g) U x = x) : ∃ y, onSections p T.pull U y = x :=
  T.descent.descend p U x fixed

def TranslationCover.invariants : InvariantSections p M P G :=
  T.descent.invariants p

end
end ACSP.Inversion.ProjectivePair.Cech
