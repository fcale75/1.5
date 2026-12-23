import ACSP.DihedralSectionTrace

/-! # The normalized trace splits the map of additive sheaves -/
namespace ACSP.Inversion.ProjectivePair.Cech.InvariantSections
open AlgebraicGeometry CategoryTheory
noncomputable section
set_option maxHeartbeats 1500000
variable {X : Scheme.{0}} {k : Type} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}
    {M P : X.Modules} {G : Type} [Group G] [Fintype G]
    (A : InvariantSections p M P G)

def average (U : X.Opens) : Sections p P U →+ Sections p M U :=
  (Fintype.card G : k)⁻¹ • A.sectionTrace U

def retraction : (additiveSheaf X).obj P ⟶ (additiveSheaf X).obj M :=
  ⟨{
    app := fun U => AddCommGrpCat.ofHom (A.average U.unop)
    naturality := by
      intro U V i
      apply ConcreteCategory.hom_ext
      intro x
      change Sections p P U.unop at x
      let h := leOfHom i.unop
      change (Fintype.card G : k)⁻¹ • A.sectionTrace V.unop (restrict p P h x) =
        restrict p M h ((Fintype.card G : k)⁻¹ • A.sectionTrace U.unop x)
      rw [A.trace_restrict,map_smul] }⟩

theorem split (unit : (Fintype.card G : k) ≠ 0) :
    (additiveSheaf X).map A.pull ≫ A.retraction = 𝟙 _ := by
  apply CategoryTheory.Sheaf.hom_ext
  ext U x
  change Sections p M U.unop at x
  change (Fintype.card G : k)⁻¹ • A.sectionTrace U.unop (onSections p A.pull _ x) = x
  rw [A.trace_pull,inv_smul_smul₀ unit]

end
end ACSP.Inversion.ProjectivePair.Cech.InvariantSections
