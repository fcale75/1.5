import ACSP.DirectImageFiber

/-! # Nonvanishing of a section under a lifted automorphism

Test generation on every smaller open. Generation of the module
of sections on a single nonaffine open would not suffice. -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory
noncomputable section
variable {X Y : Scheme.{0}} {L : Y.Modules} {t : Y ⟶ Y}
    (α : L ⟶ (Scheme.Modules.pushforward t).obj L)
    {U V : Y.Opens}

def GeneratesNear (L : Y.Modules) (y : Y) {U : Y.Opens} (u : Γ(L,U)) : Prop :=
  ∃ V : Y.Opens, ∃ h : V ≤ U, y ∈ V ∧ ∀ W : Y.Opens, ∀ b : W ≤ V,
    TensorFrame.Generator Γ(Y,W) (L.presheaf.map (homOfLE (b.trans h)).op u)

variable [IsIso t] [IsIso α]

theorem pull_generator (h : V = t ⁻¹ᵁ U) (u : Γ(L,U)) :
    TensorFrame.Generator Γ(Y,V) (pullSection α h.le u) ↔
    TensorFrame.Generator Γ(Y,U) u := by
  have : IsIso (homOfLE h.le) := show IsIso (eqToHom h) from inferInstance
  have ring : Function.Bijective (t.appLE U V h.le) :=
    (ConcreteCategory.bijective_of_isIso (Y.presheaf.map (homOfLE h.le).op)).comp
      (ConcreteCategory.bijective_of_isIso (t.app U))
  have sec : Function.Bijective (pullSection α h.le) :=
    (ConcreteCategory.bijective_of_isIso (L.presheaf.map (homOfLE h.le).op)).comp
      (ConcreteCategory.bijective_of_isIso (α.app U))
  unfold TensorFrame.Generator
  rw [← Function.Bijective.of_comp_iff _ ring,← sec.of_comp_iff']
  have eq : (fun a : Γ(Y,V) => a • pullSection α h.le u) ∘ (t.appLE U V h.le) =
      (pullSection α h.le) ∘ (fun a : Γ(Y,U) => a • u) :=
    funext fun a => (pull_smul α h.le a u).symm
  rw [eq]

theorem pull_generates_near (h : U = t ⁻¹ᵁ U) (u : Γ(L,U)) (y : Y) :
    GeneratesNear L y (pullSection α h.le u) ↔ GeneratesNear L (t y) u := by
  have step (V : Y.Opens) (le : V ≤ U) :
      TensorFrame.Generator Γ(Y,t ⁻¹ᵁ V)
        (L.presheaf.map (homOfLE ((t.preimage_mono le).trans h.ge)).op (pullSection α h.le u)) ↔
      TensorFrame.Generator Γ(Y,V) (L.presheaf.map (homOfLE le).op u) := by
    rw [pull_res]
    have r := pull_generator α (U := V) rfl (L.presheaf.map (homOfLE le).op u)
    rw [res_pull α le _ (((t.preimage_mono le).trans h.ge).trans h.le)] at r
    exact r
  have back (V W : Y.Opens) (hw : W ≤ t ⁻¹ᵁ V) : ∃ Z : Y.Opens, Z ≤ V ∧ t ⁻¹ᵁ Z = W := by
    refine ⟨inv t ⁻¹ᵁ W,?_,?_⟩
    · intro z hz
      have hz' : t (inv t z) ∈ V := hw hz
      rwa [← Scheme.Hom.comp_apply,IsIso.inv_hom_id] at hz'
    ext z
    change inv t (t z) ∈ W ↔ z ∈ W
    rw [← Scheme.Hom.comp_apply,IsIso.hom_inv_id]
    rfl
  constructor
  · rintro ⟨W,hw,hy,gen⟩
    obtain ⟨V,le,eq⟩ := back U W (hw.trans h.le)
    subst W
    exact ⟨V,le,hy,fun Z b => (step Z (b.trans le)).mp (gen _ (t.preimage_mono b))⟩
  · rintro ⟨V,le,hy,gen⟩
    refine ⟨t ⁻¹ᵁ V,(t.preimage_mono le).trans h.ge,hy,?_⟩
    intro W hw
    obtain ⟨Z,b,eq⟩ := back V W hw
    subst W
    exact (step Z (b.trans le)).mpr (gen Z b)

end
end ACSP.Inversion.ProjectivePair.Cech

