import ACSP.CechOddDescent

/-! # Gluing translation-invariant sections over a finite quotient -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace
noncomputable section
variable {X : Scheme.{0}} {M P : X.Modules} {G : Type} [Group G]
    {k : Type} [Field k] (p : X ⟶ Spec (CommRingCat.of k))

structure LocalDescent (M P : X.Modules) (G : Type) [Group G] where
  pull : M ⟶ P
  act : G → (P ⟶ P)
  comp : ∀ g h, act h ≫ act g = act (g*h)
  fixed : ∀ g, pull ≫ act g = pull
  chart : X.Opens → Prop
  basis : ∀ U : X.Opens, ∀ x ∈ U, ∃ V : X.Opens, V ≤ U ∧ chart V ∧ x ∈ V
  faithful : ∀ U : X.Opens, chart U → Function.Injective (pull.app U)
  lift : ∀ U : X.Opens, chart U → ∀ x : Γ(P,U), (∀ g, (act g).app U x = x) →
    ∃ y, pull.app U y = x

variable (T : LocalDescent M P G)

abbrev LocalDescent.inside (U : X.Opens) := {V : X.Opens // V ≤ U ∧ T.chart V}

theorem LocalDescent.covers (U : X.Opens) : U ≤ ⨆ i : T.inside U, i.val := by
  intro x hx
  obtain ⟨V,a,b,c⟩ := T.basis U x hx
  exact Opens.mem_iSup.mpr ⟨⟨V,a,b⟩,c⟩

theorem LocalDescent.injective (U : X.Opens) :
    Function.Injective (onSections p T.pull U) := by
  intro x y e
  let F : TopCat.Sheaf Ab X := ⟨M.presheaf,M.isSheaf⟩
  apply F.eq_of_locally_eq' (fun i : T.inside U => i.val) U
    (fun i => homOfLE i.property.1) (T.covers U) x y
  intro i
  apply T.faithful i.val i.property.2
  exact (onSections_restrict p T.pull i.property.1 x).trans
    ((congrArg (restrict p P i.property.1) e).trans (onSections_restrict p T.pull i.property.1 y).symm)


theorem LocalDescent.descend (U : X.Opens) (x : Sections p P U)
    (fixed : ∀ g, onSections p (T.act g) U x = x) : ∃ y, onSections p T.pull U y = x := by
  have lift (i : T.inside U) : ∃ y, onSections p T.pull i.val y = restrict p P i.property.1 x := by
    apply T.lift i.val i.property.2
    intro g
    exact (onSections_restrict p (T.act g) i.property.1 x).trans
      (congrArg (restrict p P i.property.1) (fixed g))
  choose f hf using lift
  have compatibility (i j : T.inside U) :
      restrict p M (inf_le_left : i.val ⊓ j.val ≤ i.val) (f i) =
      restrict p M (inf_le_right : i.val ⊓ j.val ≤ j.val) (f j) := by
    apply T.injective p
    rw [onSections_restrict,onSections_restrict,hf,hf,restrict_trans,restrict_trans]
  have compat (i j : T.inside U) :
      M.presheaf.map (homOfLE (inf_le_left : i.val ⊓ j.val ≤ i.val)).op (f i) =
        M.presheaf.map (homOfLE (inf_le_right : i.val ⊓ j.val ≤ j.val)).op (f j) :=
    compatibility i j
  let F : TopCat.Sheaf Ab X := ⟨M.presheaf,M.isSheaf⟩
  obtain ⟨y,hy⟩ := (F.existsUnique_gluing' (fun i : T.inside U => i.val) U
    (fun i => homOfLE i.property.1) (T.covers U) f compat).exists
  refine ⟨y,?_⟩
  let H : TopCat.Sheaf Ab X := ⟨P.presheaf,P.isSheaf⟩
  apply H.eq_of_locally_eq' (fun i : T.inside U => i.val) U
    (fun i => homOfLE i.property.1) (T.covers U) _ x
  intro i
  exact (onSections_restrict p T.pull i.property.1 y).symm.trans
    ((congrArg (onSections p T.pull i.val) (hy i)).trans (hf i))

def LocalDescent.invariants : InvariantSections p M P G :=
  ⟨T.pull,T.act,T.comp,T.fixed,T.injective p,T.descend p⟩

end
end ACSP.Inversion.ProjectivePair.Cech
