import ACSP.LineFrameNear

/-! # Testing a frame on affine subopens -/
namespace ACSP.Polarization.DoubleCover
open AlgebraicGeometry CategoryTheory TopologicalSpace Inversion Inversion.ProjectivePair.Cech
noncomputable section
set_option maxHeartbeats 1800000
variable {X : Scheme.{0}} [X.IsSeparated] {L : X.Modules} {U : X.Opens} {t : Γ(L,U)}

theorem affine_generator
    (gen : ∀ V : X.Opens, ∀ h : V ≤ U, IsAffineOpen V →
      TensorFrame.Generator Γ(X,V) (L.presheaf.map (homOfLE h).op t)) :
    TensorFrame.Generator Γ(X,U) t := by
  classical
  choose W aff mem le using fun x : U =>
    Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens x.property
  have frame (x : U) := gen (W x) (le x) (aff x)
  have cov : U ≤ ⨆ x : U, W x := fun x hx => Opens.mem_iSup.mpr ⟨⟨x,hx⟩,mem _⟩
  constructor
  · intro a b h
    change a • t = b • t at h
    apply X.sheaf.eq_of_locally_eq' W U (fun x => homOfLE (le x)) cov
    intro x
    apply (frame x).1
    have e := congrArg (fun y => L.presheaf.map (homOfLE (le x)).op y) h
    dsimp only at e
    rw [L.map_smul,L.map_smul] at e
    exact e
  intro y
  choose a ha using fun x : U => (frame x).2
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
    (gen _ (inf_le_left.trans (le x)) (IsAffineOpen.inf (aff x) (aff z))).1 ((local_eq x _ inf_le_left).trans (local_eq z _ inf_le_right).symm)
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


theorem affine_frame
    (gen : ∀ V : X.Opens, ∀ h : V ≤ U, IsAffineOpen V →
      TensorFrame.Generator Γ(X,V) (L.presheaf.map (homOfLE h).op t)) :
    LocalFrameMap.FrameOn L U t := by
  intro V h
  apply affine_generator
  intro W l hw
  unfold LocalFrameMap.res
  rw [SectionProduct.restrict_twice]
  exact gen W _ hw

end
end ACSP.Polarization.DoubleCover
#print axioms ACSP.Polarization.DoubleCover.affine_frame
