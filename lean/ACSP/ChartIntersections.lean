import ACSP.ChartLineCover

namespace ACSP.Polarization.Finiteness
open AlgebraicGeometry CategoryTheory TopologicalSpace
open Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem PointFrames
noncomputable section
set_option maxHeartbeats 1800000
variable {X : Scheme.{0}} {L H : X.Modules} {U V : X.Opens}
    {B : Type} [AddCommGroup B] {Q : PicardSystem X B} {a : B}

variable {ι : Type}

/-- The open indexed by a face of the covering simplex. -/
def patch (W : ι → X.Opens) (J : Finset ι) : X.Opens := ⨅ i : J, W i.val

variable (W : ι → X.Opens)

theorem patch_le {i : ι} {J : Finset ι} (h : i ∈ J) : patch W J ≤ W i :=
  iInf_le (fun j : J => W j.val) ⟨i,h⟩

theorem le_patch {J : Finset ι} (h : ∀ i ∈ J, U ≤ W i) : U ≤ patch W J :=
  le_iInf fun i => h _ i.property

theorem patch_anti : Antitone (patch W) :=
  fun _ _ h => le_patch W fun _ hi => patch_le W (h hi)

theorem patch_one (i : ι) : patch W {i} = W i :=
  le_antisymm (patch_le W (Finset.mem_singleton_self _))
    (le_patch W fun _ m => (Finset.mem_singleton.mp m).symm ▸ le_rfl)

theorem patch_insert [DecidableEq ι] (J : Finset ι) (j : ι) :
    patch W (insert j J) = patch W J ⊓ W j := by
  refine le_antisymm (le_inf (patch_anti W (Finset.subset_insert j J))
    (patch_le W (Finset.mem_insert_self _ _))) (le_patch W ?_)
  intro i hi
  rcases Finset.mem_insert.mp hi with rfl|h
  · exact inf_le_right
  · exact inf_le_left.trans (patch_le W h)

theorem patch_affine [IsAffineHom
    (CategoryTheory.Limits.pullback.diagonal (CategoryTheory.Limits.terminal.from X))]
    (aff : ∀ i, IsAffineOpen (W i)) {J : Finset ι} (ne : J.Nonempty) :
    IsAffineOpen (patch W J) := by
  have := ne.to_subtype
  exact IsAffineOpen.iInf (fun i : J => aff i.val)

namespace LineCover
variable (D : LineCover H L ι)

theorem patch_ne [AlgebraicGeometry.IsIntegral X] (J : Finset ι) : Nonempty (patch D.U J) := by
  refine ⟨⟨genericPoint X,?_⟩⟩
  have he : (↑(patch D.U J) : Set X) = ⋂ i : J, (D.U i.val : Set X) :=
    Opens.coe_iInf _
  change genericPoint X ∈ (patch D.U J : Set X)
  rw [he]
  apply Set.mem_iInter.mpr
  intro i
  exact ((genericPoint_spec X).mem_open_set_iff (D.U i.val).isOpen).mpr
    (by simpa using D.ne i.val)

end LineCover

end
end ACSP.Polarization.Finiteness
