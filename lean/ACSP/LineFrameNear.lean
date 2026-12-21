import ACSP.LineExtensionAffine
import ACSP.RationalFrameValue

/-! # A section generating near every point trivializes the line bundle -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace
noncomputable section
variable {X : Scheme.{0}} {L : X.Modules} {U : X.Opens} {t : Γ(L,U)}

set_option maxHeartbeats 1000000

theorem generator_of_near (gen : ∀ x ∈ U, GeneratesNear L x t) :
    TensorFrame.Generator Γ(X,U) t := by
  classical
  choose W le mem frame using fun x : U => gen x.val x.property
  have cov : U ≤ ⨆ x : U, W x := fun x hx => Opens.mem_iSup.mpr ⟨⟨x,hx⟩,mem _⟩
  constructor
  · intro a b h
    change a • t = b • t at h
    apply X.sheaf.eq_of_locally_eq' W U (fun x => homOfLE (le x)) cov
    intro x
    apply (frame x _ le_rfl).1
    have e := congrArg (fun y => L.presheaf.map (homOfLE (le x)).op y) h
    dsimp only at e
    rw [L.map_smul,L.map_smul] at e
    exact e
  intro y
  choose a ha using fun x : U => (frame x _ le_rfl).2
    (L.presheaf.map (homOfLE (le x)).op y)
  have local_eq (x : U) (V : X.Opens) (h : V ≤ W x) :
      X.presheaf.map (homOfLE h).op (a x) • L.presheaf.map (homOfLE (h.trans (le x))).op t =
        L.presheaf.map (homOfLE (h.trans (le x))).op y := by
    have e := congrArg (fun z => L.presheaf.map (homOfLE h).op z) (ha x)
    dsimp only at e
    rw [L.map_smul,SectionProduct.restrict_twice,SectionProduct.restrict_twice] at e
    exact e
  have compat (x z : U) :
      X.presheaf.map (homOfLE (inf_le_left : W x ⊓ W z ≤ W x)).op (a x) =
        X.presheaf.map (homOfLE (inf_le_right : W x ⊓ W z ≤ W z)).op (a z) :=
    (frame x _ inf_le_left).1 ((local_eq x _ inf_le_left).trans (local_eq z _ inf_le_right).symm)
  obtain ⟨c,hc⟩ := (X.sheaf.existsUnique_gluing' W U
    (fun x => homOfLE (le x)) cov a compat).exists
  refine ⟨c,?_⟩
  let F : TopCat.Sheaf Ab X := ⟨L.presheaf,L.isSheaf⟩
  apply F.eq_of_locally_eq' W U (fun x => homOfLE (le x)) cov
  intro x
  change L.presheaf.map (homOfLE (le x)).op ((show Γ(X,U) from c) • t) = _
  rw [L.map_smul]
  erw [hc x]
  exact ha x

theorem frame_of_near (gen : ∀ x ∈ U, GeneratesNear L x t) :
    LocalFrameMap.FrameOn L U t := by
  intro V h
  exact generator_of_near fun x hx => (generates_restrict h x hx t).mpr (gen x (h hx))

end
end ACSP.Inversion.ProjectivePair.Cech
