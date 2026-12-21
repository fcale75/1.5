import ACSP.FrameOnOver

/-! # A line bundle has zero higher cohomology on every affine open -/
namespace ACSP.Inversion.ProjectivePair.Cech.LocalFrameMap
open AlgebraicGeometry CategoryTheory TopologicalSpace
open TopCat Opposite TopCat.Presheaf
noncomputable section
variable {X : Scheme.{0}} {U V W : X.Opens}
open SheafOfModules CategoryTheory.Limits
variable {M : X.Modules} {e : Γ(M,U)}
set_option maxHeartbeats 1300000

def frameSections (h : FrameOn M U e) : (M.over U).GeneratingSections where
  I := Unit
  s := (M.over U).freeHomEquiv (frameGenerator h).hom
  epi := by rw [Equiv.symm_apply_apply]; infer_instance

theorem frameSections_iso (h : FrameOn M U e) : IsIso (frameSections h).π := by
  change IsIso ((M.over U).freeHomEquiv.symm ((M.over U).freeHomEquiv (frameGenerator h).hom))
  rw [Equiv.symm_apply_apply]
  infer_instance

theorem locallyFreeOne.isLocallyFree (line : locallyFreeOne M) : M.IsLocallyFree := by
  choose v mem a h using line
  have cov : (Opens.grothendieckTopology X).CoversTop v := by
    rw [Opens.coversTop_iff,IsOpenCover]
    exact top_unique fun x _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨x,mem x⟩
  let q : M.LocalGeneratorsData := {
    I := X
    X := v
    coversTop := cov
    generators := fun x => frameSections (h x) }
  have : q.IsLocallyFreeData := ⟨fun x => frameSections_iso (h x)⟩
  exact q.isLocallyFree

theorem locallyFreeOne.acyclic (line : locallyFreeOne M) : affineAcyclic M := by
  obtain ⟨q,hq⟩ := line.isLocallyFree.exists_isLocallyFreeData
  have : M.IsQuasicoherent := q.quasiCoherentData.isQuasicoherent
  exact affineAcyclic_of_quasicoherent M

end
end ACSP.Inversion.ProjectivePair.Cech.LocalFrameMap

