import ACSP.LinePointExt
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-! # Gluing sections specified by their values at the rational points -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace
open ACSP.Arithmetic.HamiltonSplit
noncomputable section
variable {k P : Type} [Field k] {X : Scheme.{0}} {U V : X.Opens}
    {p : X ⟶ Spec (CommRingCat.of k)} {r : P → (Spec (CommRingCat.of k) ⟶ X)}
    {L : X.Modules}
set_option maxHeartbeats 1200000
open LocalFrameMap RationalValue

namespace PointFrames
variable (B : PointFrames p r L)

theorem covers [JacobsonSpace X] (W : P → X.Opens) (mem : ∀ x, origin (r x) ∈ W x)
    (points : ∀ z : X, IsClosed ({z} : Set X) → ∃ x, origin (r x) = z) :
    (⊤ : X.Opens) ≤ ⨆ x, W x := by
  intro z _
  by_contra h
  let A := (⨆ x, W x : X.Opens)
  obtain ⟨y,hy,cl⟩ := nonempty_inter_closedPoints (show ((A : Set X)ᶜ).Nonempty from ⟨z,h⟩)
    A.isOpen.isClosed_compl.isLocallyClosed
  obtain ⟨x,rfl⟩ := points y cl
  exact hy (Opens.mem_iSup.mpr ⟨x,mem x⟩)

def Represented (f : P → k) : Prop :=
  ∀ x, ∃ W : X.Opens, origin (r x) ∈ W ∧ ∃ s : Sections p L W,
    ∀ y (hy : origin (r y) ∈ W), B.ev y hy s = f y

variable [AlgebraicGeometry.IsReduced X] [JacobsonSpace X]

theorem glue (f : P → k) (hf : B.Represented f) :
    ∃ z : Sections p L ⊤, ∀ x, B.ev x (U := ⊤) trivial z = f x := by
  choose W mem s hs using hf
  let F : TopCat.Sheaf Ab X := ⟨L.presheaf,L.isSheaf⟩
  have agree (i j : P) : restrict p L (inf_le_left : W i ⊓ W j ≤ W i) (s i) =
      restrict p L inf_le_right (s j) := by
    apply B.eq_of_ev
    intro x hx
    rw [B.ev_res,B.ev_res,hs i,hs j]
  obtain ⟨z,hz⟩ := (F.existsUnique_gluing' W ⊤ (fun _ => homOfLE le_top)
    (covers W mem B.cover) s (fun i j => agree i j)).exists
  refine ⟨z,fun x => ?_⟩
  have e : restrict p L (show W x ≤ ⊤ from le_top) z = s x := hz x
  rw [← B.ev_res x (show W x ≤ ⊤ from le_top) (mem x),e,hs]

end PointFrames
end
end ACSP.Inversion.ProjectivePair.Cech
