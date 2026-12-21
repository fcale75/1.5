import ACSP.LineTensorPairing
import ACSP.LinePullbackAcyclic

/-! # Cancelling a twist from the spectrum of a local ring -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory LocalFrameMap
noncomputable section
variable {X : Scheme.{0}} {M N : X.Modules}
set_option maxHeartbeats 1500000

namespace LocalFrameMap.LocalIso

def onTop (u : LocalIso M N ⊤) : M ⟶ N :=
  show SheafOfModules.Hom _ _ from ⟨{
    app := fun V => ModuleCat.ofHom (u.map V.unop le_top)
    naturality := by
      intro V W i
      ext x
      exact u.natural le_top (leOfHom i.unop) x }⟩

def global (u : LocalIso M N ⊤) : M ≅ N :=
  have : IsIso u.onTop := by
    apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
    intro V
    rw [ConcreteCategory.isIso_iff_bijective]
    exact u.bij V le_top
  asIso u.onTop

end LocalFrameMap.LocalIso

variable {A : Type} [CommRing A]
local notation "S" => Spec (CommRingCat.of A)

/-- The two bundles represent the same relative Picard class, with
the base twist recorded by its pairing on sections. -/
def BaseTwist (π : X ⟶ S) (M N : X.Modules) : Prop :=
  ∃ B : (S).Modules, locallyFreeOne B ∧
    Nonempty (TensorPairing M ((Scheme.Modules.pullback π).obj B) N)

theorem BaseTwist.trivial [IsLocalRing A] {π : X ⟶ S} (h : BaseTwist π M N) :
    Nonempty (M ≅ N) := by
  obtain ⟨B,line,⟨t⟩⟩ := h
  obtain ⟨U,mem,e,he⟩ := line (IsLocalRing.closedPoint A)
  have eq : U = ⊤ := eq_top_iff.mpr fun x _ =>
    (IsLocalRing.specializes_closedPoint (show PrimeSpectrum A from x)).mem_open U.2 mem
  subst U
  exact ⟨(t.atFrame (inverseImage_frame π he)).global⟩

end
end ACSP.Inversion.ProjectivePair.Cech
