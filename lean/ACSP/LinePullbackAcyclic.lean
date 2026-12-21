import ACSP.LineAffineVanishing
import ACSP.OddCohomologyLimit
import ACSP.FirstSpaceOverAlgebra

/-! # Affine vanishing for every pullback of the line bundle -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace
open TopCat Opposite TopCat.Presheaf
noncomputable section
variable {X : Scheme.{0}} {U V W : X.Opens}

namespace LocalFrameMap
variable {L M : X.Modules}

theorem locallyFreeOne.acyclic_iso (line : locallyFreeOne L) (e : M ≅ L) :
    affineAcyclic M := by
  obtain ⟨q,hq⟩ := line.isLocallyFree.exists_isLocallyFreeData
  have : M.IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso e.symm
      q.quasiCoherentData.isQuasicoherent
  exact affineAcyclic_of_quasicoherent M

theorem locallyFreeOne.acyclic_pull (line : locallyFreeOne L) {Y : Scheme.{0}} (f : Y ⟶ X) :
    affineAcyclic ((Scheme.Modules.pullback f).obj L) := by
  apply locallyFreeOne.acyclic
  intro y
  obtain ⟨U,mem,e,fr⟩ := line (f y)
  exact ⟨f ⁻¹ᵁ U,mem,_,inverseImage_frame f fr⟩

end LocalFrameMap

variable {k : Type} [Field k]

theorem FirstSpace.scalarAcyclic (C : FirstSpace k) (line : LocalFrameMap.locallyFreeOne C.L)
    (A : Type) [CommRing A] [Algebra k A] : affineAcyclic (C.scalarLine A) :=
  line.acyclic_pull _

theorem OddCohomology.allAcyclic {Z : Over (Spec (CommRingCat.of k))} [GrpObj Z]
    {L : Z.left.Modules} (line : LocalFrameMap.locallyFreeOne L) (j : OddIndex) :
    affineAcyclic (OddCohomology.bundle L j) :=
  line.acyclic_pull _

end
end ACSP.Inversion.ProjectivePair.Cech

