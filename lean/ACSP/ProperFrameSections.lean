import ACSP.FlatFrameSections

namespace ACSP.Inversion.ProjectivePair.Cech.LocalFrameMap
open AlgebraicGeometry CategoryTheory Scheme.Modules
noncomputable section
set_option maxHeartbeats 2200000
variable {X Y Z : Scheme.{0}} {f : Y ⟶ X} {p q : Z ⟶ Y} {g : Z ⟶ X}
  {M N : X.Modules} {U : X.Opens}


theorem pull_frame_bijective (f : Y ⟶ X) (iso : IsIso (f.app U))
    {e : Γ(M,U)} (he : FrameOn M U e) :
    Function.Bijective ((pull f M).app U) := by
  have bij := (ConcreteCategory.isIso_iff_bijective _).mp iso
  have gen : TensorFrame.Generator Γ(X,U) e := by
    have b := he U le_rfl
    unfold res at b
    change TensorFrame.Generator Γ(X,U) (M.presheaf.map (𝟙 (.op U)) e) at b
    rw [M.presheaf.map_id] at b
    exact b
  constructor
  · intro x y eq
    obtain ⟨a,rfl⟩ := gen.2 x
    obtain ⟨b,rfl⟩ := gen.2 y
    change pullSection f M U (a • e) = pullSection f M U (b • e) at eq
    rw [pull_smul,pull_smul] at eq
    have ab := (pull_generator f he).1 eq
    exact congrArg (fun c : Γ(X,U) => c • e) (bij.1 ab)
  · intro x
    obtain ⟨c,hc⟩ := (pull_generator f he).2 x
    change c • pullSection f M U e = x at hc
    obtain ⟨b,hb⟩ := bij.2 c
    refine ⟨b • e,?_⟩
    change pullSection f M U (b • e) = x
    rw [pull_smul,hb,hc]

theorem pull_injective_of_functions (f : Y ⟶ X) (func : ∀ V, IsAffineOpen V → IsIso (f.app V))
    (free : locallyFreeOne M) (U : X.Opens) :
    Function.Injective ((pull f M).app U) := by
  intro x y e
  let F : TopCat.Sheaf Ab X := ⟨M.presheaf,M.isSheaf⟩
  apply F.eq_of_locally_eq' (fun i : frameOpens M U => i.val) U
    (fun i => homOfLE i.property.1) (frameOpens_cover free U) x y
  intro i
  obtain ⟨_,a,_,he⟩ := i.property
  apply (pull_frame_bijective f (func _ a) he).1
  change (pull f M).app _ (res M i.property.1 x) = (pull f M).app _ (res M i.property.1 y)
  rw [naturality,naturality,e]

theorem pull_sections_of_functions (f : Y ⟶ X) (func : ∀ V, IsAffineOpen V → IsIso (f.app V))
    (free : locallyFreeOne M) (x : Γ(directImage M f,U))
    :
    ∃ y, (pull f M).app U y = x := by
  let P := directImage M f
  have lift (i : frameOpens M U) : ∃ y, (pull f M).app i.val y = res P i.property.1 x := by
    obtain ⟨e,he⟩ := i.property.2.2
    exact (pull_frame_bijective f (func _ i.property.2.1) he).2 _
  choose t ht using lift
  have compat (i j : frameOpens M U) :
      M.presheaf.map (homOfLE (inf_le_left : i.val ⊓ j.val ≤ i.val)).op (t i) =
        M.presheaf.map (homOfLE (inf_le_right : i.val ⊓ j.val ≤ j.val)).op (t j) := by
    apply pull_injective_of_functions f func free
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

theorem pull_iso_of_functions (f : Y ⟶ X) (func : ∀ V, IsAffineOpen V → IsIso (f.app V))
    (free : locallyFreeOne M) : IsIso (pull f M) := by
  apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
  intro V
  rw [ConcreteCategory.isIso_iff_bijective]
  exact ⟨pull_injective_of_functions f func free V,pull_sections_of_functions f func free⟩

end
end ACSP.Inversion.ProjectivePair.Cech.LocalFrameMap

