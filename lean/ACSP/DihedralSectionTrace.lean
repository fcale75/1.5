import ACSP.DihedralSplitInjection

/-! # Averaging the sections of a line bundle over a cover -/
namespace ACSP.Inversion.ProjectivePair.Cech.InvariantSections
open AlgebraicGeometry CategoryTheory
noncomputable section
set_option maxHeartbeats 1500000
variable {X : Scheme.{0}} {k : Type} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}
    {M P : X.Modules} {G : Type} [Group G] [Fintype G]
    (A : InvariantSections p M P G)

theorem sum_section (U : X.Opens) (x : Sections p P U) :
    ∃ y, onSections p A.pull U y = ∑ g, onSections p (A.act g) U x := by
  apply A.descend
  intro g
  rw [map_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun h => ?_)
  rw [show (Equiv.mulLeft g) h = g*h from rfl,← A.comp]
  rfl

def sectionTrace (U : X.Opens) : Sections p P U →+ Sections p M U :=
  AddMonoidHom.mk' (fun x => (A.sum_section U x).choose) (by
    intro x y
    apply A.inj U
    rw [map_add,(A.sum_section U _).choose_spec,(A.sum_section U _).choose_spec,
      (A.sum_section U _).choose_spec]
    simp only [map_add,Finset.sum_add_distrib])

theorem trace_apply (U : X.Opens) (x : Sections p P U) :
    onSections p A.pull U (A.sectionTrace U x) = ∑ g, onSections p (A.act g) U x :=
  (A.sum_section U x).choose_spec

theorem trace_restrict {U V : X.Opens} (h : V ≤ U) (x : Sections p P U) :
    A.sectionTrace V (restrict p P h x) = restrict p M h (A.sectionTrace U x) := by
  apply A.inj V
  rw [A.trace_apply,onSections_restrict,A.trace_apply,map_sum]
  simp only [onSections_restrict]

theorem trace_pull (U : X.Opens) (x : Sections p M U) :
    A.sectionTrace U (onSections p A.pull U x) = (Fintype.card G : k) • x := by
  apply A.inj U
  rw [A.trace_apply,map_smul]
  have w (g : G) : onSections p (A.act g) U (onSections p A.pull U x) =
      onSections p A.pull U x := by
    change onSections p (A.pull ≫ A.act g) U x = _
    rw [A.fixed]
  simp only [w,Finset.sum_const,Finset.card_univ,Nat.cast_smul_eq_nsmul]

end
end ACSP.Inversion.ProjectivePair.Cech.InvariantSections
