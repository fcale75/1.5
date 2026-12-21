import ACSP.LocalTranslationDescent
import ACSP.FrameTorsorDescent

/-! # Invariants of the direct image of the pullback of a line bundle -/
namespace ACSP.Inversion.ProjectivePair.Cech.LocalFrameMap
open AlgebraicGeometry CategoryTheory
noncomputable section
variable {X : Scheme.{0}} {M P : X.Modules} {U V W : X.Opens}

variable {Y : Scheme.{0}} (f : Y ⟶ X) {G : Type} [Group G]

def locallyFreeOne (M : X.Modules) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ ∃ e : Γ(M,U), FrameOn M U e

theorem affine_frame (free : locallyFreeOne M) (U : X.Opens) (x : X) (mem : x ∈ U) :
    ∃ V : X.Opens, V ≤ U ∧ (IsAffineOpen V ∧ ∃ e : Γ(M,V), FrameOn M V e) ∧ x ∈ V := by
  obtain ⟨W,hw,e,h⟩ := free x
  obtain ⟨_,⟨V,hV,rfl⟩,hx,le⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (show x ∈ ((U ⊓ W : X.Opens) : Set X) from ⟨mem,hw⟩) (U ⊓ W).isOpen
  have a : V ≤ U ⊓ W := le
  refine ⟨V,a.trans inf_le_left,⟨hV,res M (a.trans inf_le_right) e,?_⟩,hx⟩
  intro T b
  unfold res
  rw [SectionProduct.restrict_twice]
  exact h T _

structure LineAction (M : X.Modules) (G : Type) [Group G] where
  act : G → (directImage M f ⟶ directImage M f)
  comp : ∀ g h, act h ≫ act g = act (g*h)
  fixed : ∀ g, pull f M ≫ act g = pull f M
  affine : ∀ U : X.Opens, IsAffineOpen U → onFunctions f M act U

variable {f} (A : LineAction f M G)

def LineAction.descent (free : locallyFreeOne M) : LocalDescent M (directImage M f) G where
  pull := pull f M
  act := A.act
  comp := A.comp
  fixed := A.fixed
  chart U := IsAffineOpen U ∧ ∃ e : Γ(M,U), FrameOn M U e
  basis := affine_frame free
  faithful := by
    rintro U ⟨aff,e,fr⟩
    exact (A.affine U aff).injective fr
  lift := by
    rintro U ⟨aff,e,fr⟩
    exact (A.affine U aff).descend fr A.fixed

variable {k : Type} [Field k] (p : X ⟶ Spec (CommRingCat.of k))
def LineAction.invariants (free : locallyFreeOne M) :
    InvariantSections p M (directImage M f) G :=
  (A.descent free).invariants p

end
end ACSP.Inversion.ProjectivePair.Cech.LocalFrameMap
