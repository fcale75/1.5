import ACSP.BundleSquareInvolution

/-! # Every endomorphism of a line bundle is multiplication by a global function -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped TensorProduct
noncomputable section
variable {X : Scheme.{0}} {L M N : X.Modules} {U V W : X.Opens}

def FrameOn (L : X.Modules) (U : X.Opens) : Prop :=
  ∃ t : Γ(L,U), TensorFrame.Generator Γ(X,U) t ∧
    ∀ V : X.Opens, ∀ a : V ≤ U,
      TensorFrame.Generator Γ(X,V) (L.presheaf.map (homOfLE a).op t)

def LineBundle (L : X.Modules) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ FrameOn L U

namespace FrameOn
variable (f : L ⟶ L)

theorem smaller (t : FrameOn L U) (a : V ≤ U) : FrameOn L V := by
  obtain ⟨x,_,h⟩ := t
  refine ⟨_,h V a,fun W b => ?_⟩
  rw [SectionProduct.restrict_twice]
  exact h W _

theorem coefficient (t : FrameOn L U) :
    ∃ c : Γ(X,U), ∀ x : Γ(L,U), f.app U x = c • x := by
  obtain ⟨x,b,_⟩ := t
  obtain ⟨c,e⟩ := b.2 (f.app U x)
  refine ⟨c,fun y => ?_⟩
  obtain ⟨a,rfl⟩ := b.2 y
  change f.app U (a • x) = c • a • x
  rw [f.app_smul,← e,smul_comm]

def value (t : FrameOn L U) : Γ(X,U) := (coefficient f t).choose

theorem value_eq (t : FrameOn L U) (x : Γ(L,U)) :
    f.app U x = value f t • x := (coefficient f t).choose_spec x

theorem compatible (t : FrameOn L U) (a : V ≤ U) :
    X.presheaf.map (homOfLE a).op (value f t) = value f (t.smaller a) := by
  let x := t.choose
  have h := t.choose_spec.2
  apply (h V a).1
  have nat : L.presheaf.map (homOfLE a).op (f.app U x) =
      f.app V (L.presheaf.map (homOfLE a).op x) :=
    (congrArg (fun m : Γ(L,U) ⟶ Γ(L,V) => m x)
      (f.mapPresheaf.naturality (homOfLE a).op)).symm
  rw [value_eq f t,L.map_smul,value_eq f (t.smaller a)] at nat
  exact nat

end FrameOn

namespace LineBundle

theorem scalar (h : LineBundle L) (f : L ⟶ L) :
    ∃ c : Γ(X,⊤), ∀ U : X.Opens, ∀ x : Γ(L,U),
      f.app U x = X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op c • x := by
  let D := {V : X.Opens // FrameOn L V}
  have cover : (⊤ : X.Opens) ≤ ⨆ i : D, i.val := by
    intro x _
    obtain ⟨V,hx,t⟩ := h x
    exact Opens.mem_iSup.mpr ⟨⟨V,t⟩,hx⟩
  have compat (i j : D) :
      X.presheaf.map (homOfLE (inf_le_left : i.val ⊓ j.val ≤ i.val)).op (i.property.value f) =
        X.presheaf.map (homOfLE (inf_le_right : i.val ⊓ j.val ≤ j.val)).op (j.property.value f) := by
    rw [FrameOn.compatible,FrameOn.compatible]
  obtain ⟨c,hc⟩ := (X.sheaf.existsUnique_gluing' (fun i : D => i.val) ⊤
    (fun _ => homOfLE le_top) cover (fun i => i.property.value f) compat).exists
  refine ⟨c,fun U x => ?_⟩
  let F : TopCat.Sheaf Ab X := ⟨L.presheaf,L.isSheaf⟩
  have cov : U ≤ ⨆ i : D, U ⊓ i.val := by
    intro z hz
    obtain ⟨V,hv,t⟩ := h z
    exact Opens.mem_iSup.mpr ⟨⟨V,t⟩,hz,hv⟩
  apply F.eq_of_locally_eq' (fun i : D => U ⊓ i.val) U (fun _ => homOfLE inf_le_left) cov
  intro i
  let a : U ⊓ i.val ≤ U := inf_le_left
  have nat : L.presheaf.map (homOfLE a).op (f.app U x) =
      f.app _ (L.presheaf.map (homOfLE a).op x) :=
    (congrArg (fun m : Γ(L,U) ⟶ Γ(L,U ⊓ i.val) => m x)
      (f.mapPresheaf.naturality (homOfLE a).op)).symm
  refine nat.trans ?_
  change f.app _ _ = L.presheaf.map (homOfLE a).op (_ • x)
  have b : FrameOn L (U ⊓ i.val) := i.property.smaller inf_le_right
  erw [FrameOn.value_eq f b,L.map_smul,← Functor.map_comp_apply]
  exact congrArg (fun z : Γ(X,U ⊓ i.val) => z • L.presheaf.map (homOfLE a).op x)
    (hc ⟨U ⊓ i.val,b⟩).symm

end LineBundle
end
end ACSP.Inversion.ProjectivePair.Cech
