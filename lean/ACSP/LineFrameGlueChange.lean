import ACSP.LineFrameLocalChange

/-! # Gluing the changed section on an arbitrary open -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace
open ACSP.Arithmetic.HamiltonSplit
noncomputable section
variable {k P : Type} [Field k] {X : Scheme.{0}} {U V : X.Opens}
    {p : X ⟶ Spec (CommRingCat.of k)} {r : P → (Spec (CommRingCat.of k) ⟶ X)}
    {M N L : X.Modules}
set_option maxHeartbeats 1200000
open LocalFrameMap RationalValue

namespace PointFrames
variable (B : PointFrames p r L)
variable (A : PointFrames p r M) [AddCommGroup P] {R : LocalFunctions k P}
    {c : P → kˣ} (g : Germs r R)
    (hc : R.RegularChange A.coordinates B.coordinates c)
variable [AlgebraicGeometry.IsReduced X] [JacobsonSpace X]

include g hc in
theorem change_exists (s : Γ(M,U)) :
    ∃ t : Γ(L,U), ∀ x (hx : origin (r x) ∈ U), B.ev x hx t = (c x).val * A.ev x hx s := by
  let I := {x : P // origin (r x) ∈ U}
  choose W sub mem t ht using fun x : I => B.local_change A g hc s x.val x.property
  have cov : U ≤ ⨆ x, W x := by
    intro z hz
    by_contra bad
    let V := (⨆ x, W x : X.Opens)
    have ne : ((U : Set X) ∩ (V : Set X)ᶜ).Nonempty := ⟨z,hz,bad⟩
    obtain ⟨y,hy,cl⟩ := nonempty_inter_closedPoints ne
      (U.isOpen.isLocallyClosed.inter V.isOpen.isClosed_compl.isLocallyClosed)
    obtain ⟨x,rfl⟩ := B.cover y cl
    exact hy.2 (Opens.mem_iSup.mpr ⟨⟨x,hy.1⟩,mem _⟩)
  have agree (i j : I) : LocalFrameMap.res L (inf_le_left : W i ⊓ W j ≤ W i) (t i) =
      LocalFrameMap.res L inf_le_right (t j) := by
    apply B.eq_of_ev
    intro y hy
    rw [B.ev_restrict,B.ev_restrict,ht i y _ (sub i hy.1),ht j y _ (sub j hy.2)]
  let F : TopCat.Sheaf Ab X := ⟨L.presheaf,L.isSheaf⟩
  obtain ⟨z,hz⟩ := (F.existsUnique_gluing' W U (fun i => homOfLE (sub i)) cov t
    (fun i j => agree i j)).exists
  refine ⟨z,fun x hx => ?_⟩
  let i : I := ⟨x,hx⟩
  have e : LocalFrameMap.res L (sub i) z = t i := hz i
  rw [← B.ev_restrict x (sub i) (mem i),e]
  exact ht i x (mem i) hx

end PointFrames
end
end ACSP.Inversion.ProjectivePair.Cech
