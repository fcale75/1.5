import ACSP.CancelLineLocal

/-! # Comparing the sections paired with every local section of the common factor -/
namespace ACSP.Inversion.ProjectivePair.Cech.TensorPairing
open AlgebraicGeometry CategoryTheory TopologicalSpace LocalFrameMap
noncomputable section
variable {X : Scheme.{0}} {M N B L : X.Modules} {U V W : X.Opens}
    (T : TensorPairing M B L) (S : TensorPairing N B L)
set_option maxHeartbeats 1200000

theorem glue_agrees (line : locallyFreeOne B) (x : Γ(M,U)) :
    ∃ y : Γ(N,U), T.agrees S x y := by
  let F : TopCat.Sheaf Ab X := ⟨N.presheaf,N.isSheaf⟩
  have loc (i : FrameCover B U) :
      ∃ y : Γ(N,i.val), T.agrees S (LocalFrameMap.res M i.property.1 x) y := by
    obtain ⟨t,ht⟩ := i.property.2
    obtain ⟨y,e⟩ := (S.frame t ht).2 (T.mul _ (LocalFrameMap.res M i.property.1 x) t)
    exact ⟨y,T.local_agrees S ht e.symm⟩
  choose f hf using loc
  have compat (i j : FrameCover B U) :
      LocalFrameMap.res N (inf_le_left : i.val ⊓ j.val ≤ i.val) (f i) =
        LocalFrameMap.res N (inf_le_right : i.val ⊓ j.val ≤ j.val) (f j) := by
    have hi := (hf i).restrict T S (inf_le_left : i.val ⊓ j.val ≤ i.val)
    have hj := (hf j).restrict T S (inf_le_right : i.val ⊓ j.val ≤ j.val)
    unfold LocalFrameMap.res at hi hj
    rw [SectionProduct.restrict_twice] at hi hj
    exact hi.unique T S line hj
  obtain ⟨y,hy⟩ := (F.existsUnique_gluing' (fun i : FrameCover B U => i.val) U
    (fun i => homOfLE i.property.1) (frame_cover line U) f compat).exists
  refine ⟨y,?_⟩
  intro V i t
  let G : TopCat.Sheaf Ab X := ⟨L.presheaf,L.isSheaf⟩
  apply G.eq_of_locally_eq' (fun j : FrameCover B V => j.val) V
    (fun j => homOfLE j.property.1) (frame_cover line V)
  intro j
  let m : FrameCover B U := ⟨j.val,j.property.1.trans i,j.property.2⟩
  have h := (hf m).value T S (LocalFrameMap.res B j.property.1 t)
  rw [← hy m] at h
  rw [← T.natural,← S.natural]
  unfold LocalFrameMap.res
  rw [SectionProduct.restrict_twice,SectionProduct.restrict_twice]
  exact h

end
end ACSP.Inversion.ProjectivePair.Cech.TensorPairing
