import ACSP.FlatFrameLocal

namespace ACSP.Inversion.ProjectivePair.Cech.LocalFrameMap
open AlgebraicGeometry CategoryTheory Scheme.Modules
noncomputable section
set_option maxHeartbeats 2200000
variable {X Y Z : Scheme.{0}} {f : Y ⟶ X} {p q : Z ⟶ Y} {g : Z ⟶ X}
  {M N : X.Modules} {U : X.Opens}


abbrev frameOpens (M : X.Modules) (U : X.Opens) :=
  {V : X.Opens // V ≤ U ∧ IsAffineOpen V ∧ ∃ e : Γ(M,V), FrameOn M V e}

theorem frameOpens_cover (free : locallyFreeOne M) (U : X.Opens) :
    U ≤ ⨆ i : frameOpens M U, i.val := by
  intro x hx
  obtain ⟨V,a,b,c⟩ := affine_frame free U x hx
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨V,a,b⟩,c⟩

theorem flat_injective (f : Y ⟶ X) [IsAffineHom f] [Flat f] [Surjective f]
    (free : locallyFreeOne M) (U : X.Opens) :
    Function.Injective ((pull f M).app U) := by
  intro x y e
  let F : TopCat.Sheaf Ab X := ⟨M.presheaf,M.isSheaf⟩
  apply F.eq_of_locally_eq' (fun i : frameOpens M U => i.val) U
    (fun i => homOfLE i.property.1) (frameOpens_cover free U) x y
  intro i
  obtain ⟨_,a,_,he⟩ := i.property
  apply flat_frame_injective f a he
  change (pull f M).app _ (res M i.property.1 x) = (pull f M).app _ (res M i.property.1 y)
  rw [naturality,naturality,e]

theorem flat_sections (sq : IsPullback p q f f) [IsAffineHom f] [Flat f] [Surjective f]
    (free : locallyFreeOne M) (x : Γ(directImage M f,U))
    (eq : (viaMap (rfl : p ≫ f = p ≫ f) M).app U x =
          (viaMap sq.w.symm M).app U x) :
    ∃ y, (pull f M).app U y = x := by
  let P := directImage M f
  have lift (i : frameOpens M U) : ∃ y, (pull f M).app i.val y = res P i.property.1 x := by
    obtain ⟨e,he⟩ := i.property.2.2
    apply flat_frame_local sq i.property.2.1 he
    rw [naturality,naturality,eq]
  choose t ht using lift
  have compat (i j : frameOpens M U) :
      M.presheaf.map (homOfLE (inf_le_left : i.val ⊓ j.val ≤ i.val)).op (t i) =
        M.presheaf.map (homOfLE (inf_le_right : i.val ⊓ j.val ≤ j.val)).op (t j) := by
    apply flat_injective f free
    change (pull f M).app (i.val ⊓ j.val) (res M inf_le_left (t i)) =
      (pull f M).app (i.val ⊓ j.val) (res M inf_le_right (t j))
    rw [naturality,naturality,ht,ht]
    unfold res
    rw [SectionProduct.restrict_twice,SectionProduct.restrict_twice]
  let F : TopCat.Sheaf Ab X := ⟨M.presheaf,M.isSheaf⟩
  obtain ⟨y,hy⟩ := (F.existsUnique_gluing' (fun i : frameOpens M U => i.val) U
    (fun i => homOfLE i.property.1) (frameOpens_cover free U) t compat).exists
  refine ⟨y,?_⟩
  let H : TopCat.Sheaf Ab X := ⟨P.presheaf,P.isSheaf⟩
  apply H.eq_of_locally_eq' (fun i : frameOpens M U => i.val) U
    (fun i => homOfLE i.property.1) (frameOpens_cover free U) _ x
  intro i
  exact (naturality (pull f M) i.property.1 y).symm.trans
    ((congrArg ((pull f M).app i.val) (hy i)).trans (ht i))

end
end ACSP.Inversion.ProjectivePair.Cech.LocalFrameMap
