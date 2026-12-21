import ACSP.LineAffineFrame
import ACSP.RigidBundleScalar

/-! # A section of a line bundle on an integral scheme is determined on a dense open -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace
noncomputable section
variable {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    {L : X.Modules} {U V : X.Opens}
set_option maxHeartbeats 1000000

namespace LocalFrameMap

theorem dense_res (free : locallyFreeOne L) (h : V ≤ U) [Nonempty V] :
    Function.Injective (res L h) := by
  intro a b eq
  choose W mem t gen using fun x : U => free x.val
  let F : TopCat.Sheaf Ab X := ⟨L.presheaf,L.isSheaf⟩
  have cov : U ≤ ⨆ x : U, U ⊓ W x := fun x hx =>
    Opens.mem_iSup.mpr ⟨⟨x,hx⟩,hx,mem _⟩
  apply F.eq_of_locally_eq' (fun x : U => U ⊓ W x) U (fun _ => homOfLE inf_le_left) cov
  intro x
  let A := U ⊓ W x
  let i : A ≤ U := inf_le_left
  let j : A ≤ W x := inf_le_right
  let m : A ⊓ V ≤ A := inf_le_left
  have ne : Nonempty A := ⟨⟨x.val,x.property,mem x⟩⟩
  have : Nonempty (A ⊓ V : X.Opens) := by
    exact ⟨⟨genericPoint X,((genericPoint_spec X).mem_open_set_iff A.isOpen).mpr
      (by simpa using ne),((genericPoint_spec X).mem_open_set_iff V.isOpen).mpr
      (by simpa using (inferInstance : Nonempty V))⟩⟩
  obtain ⟨c,hc⟩ := (gen x A j).2 (res L i a)
  obtain ⟨d,hd⟩ := (gen x A j).2 (res L i b)
  have same : res L m (res L i a) = res L m (res L i b) := by
    have e := congrArg (res L (inf_le_right : A ⊓ V ≤ V)) eq
    unfold res at e ⊢
    simp only [SectionProduct.restrict_twice] at e ⊢
    exact e
  have cd : c = d := by
    apply map_injective_of_isIntegral X (homOfLE m)
    apply (gen x _ (m.trans j)).1
    rw [← hc,← hd] at same
    unfold res at same
    rw [L.map_smul,L.map_smul,SectionProduct.restrict_twice] at same
    exact same
  exact hc.symm.trans (cd.symm ▸ hd)

end LocalFrameMap
end
end ACSP.Inversion.ProjectivePair.Cech

