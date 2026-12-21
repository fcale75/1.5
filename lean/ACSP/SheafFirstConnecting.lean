import ACSP.SheafFirstScalar

/-! # Connecting map from global sections to first sheaf cohomology -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace CategoryTheory.Abelian
noncomputable section
variable {X : TopCat.{0}} {U : Opens X} (P : SectionObject U)
    {S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{0} X)}

theorem SectionObject.eval_add (F : TopCat.Sheaf AddCommGrpCat.{0} X) (f g : P.A ⟶ F) :
    P.eval F (f+g) = P.eval F f + P.eval F g := by
  have h (a : P.A ⟶ F) : P.eval F a = a.hom.app (.op U) (P.eval _ (𝟙 _)) := by
    rw [← P.natural,Category.id_comp]
  rw [h (f+g),h f,h g]
  rfl

theorem SectionObject.inverse_add (F : TopCat.Sheaf AddCommGrpCat.{0} X)
    (x y : F.obj.obj (.op U)) :
    (P.eval F).symm (x+y) = (P.eval F).symm x + (P.eval F).symm y := by
  apply (P.eval F).injective
  rw [P.eval_add,Equiv.apply_symm_apply,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

variable [HasExt.{1} (TopCat.Sheaf AddCommGrpCat.{0} X)]

def SectionObject.connect (ex : S.ShortExact) :
    S.X₃.obj.obj (.op U) →+ Ext.{1} P.A S.X₁ 1 :=
  AddMonoidHom.mk' (fun x => (Ext.mk₀ ((P.eval S.X₃).symm x)).comp ex.extClass (zero_add 1))
    (by intro x y; rw [P.inverse_add,Ext.mk₀_add,Ext.add_comp])

theorem SectionObject.connect_eq_zero (ex : S.ShortExact) (x : S.X₃.obj.obj (.op U)) :
    P.connect ex x = 0 ↔ ∃ y, S.g.hom.app (.op U) y = x := by
  constructor
  · intro h
    obtain ⟨b,hb⟩ := Ext.covariant_sequence_exact₃ P.A ex
      (Ext.mk₀ ((P.eval S.X₃).symm x)) (show 0+1=1 from rfl) h
    obtain ⟨g,rfl⟩ := (Ext.mk₀_bijective P.A S.X₂).2 b
    rw [Ext.mk₀_comp_mk₀] at hb
    have eq := (Ext.mk₀_bijective P.A S.X₃).1 hb
    exact ⟨P.eval S.X₂ g,by rw [← P.natural,eq]; exact Equiv.apply_symm_apply _ _⟩
  rintro ⟨y,rfl⟩
  obtain ⟨f,rfl⟩ := (P.eval S.X₂).surjective y
  rw [← P.natural]
  change (Ext.mk₀ ((P.eval S.X₃).symm _)).comp ex.extClass (zero_add 1) = 0
  rw [Equiv.symm_apply_apply,← Ext.mk₀_comp_mk₀_assoc,ex.comp_extClass,Ext.comp_zero]

theorem SectionObject.connect_onto (ex : S.ShortExact) [TopCat.Sheaf.IsFlasque S.X₂] :
    Function.Surjective (P.connect ex) := by
  intro z
  obtain ⟨b,rfl⟩ := Ext.covariant_sequence_exact₁ P.A ex z ((P.acyclic S.X₂ 0).elim _ _) rfl
  obtain ⟨g,rfl⟩ := (Ext.mk₀_bijective P.A S.X₃).2 b
  refine ⟨P.eval S.X₃ g,?_⟩
  change (Ext.mk₀ ((P.eval S.X₃).symm _)).comp ex.extClass (zero_add 1) = _
  rw [Equiv.symm_apply_apply]

theorem SectionObject.connect_natural (ex : S.ShortExact) (f : S ⟶ S)
    (x : S.X₃.obj.obj (.op U)) :
    (P.connect ex x).comp (Ext.mk₀ f.τ₁) (add_zero 1) =
      P.connect ex (f.τ₃.hom.app (.op U) x) := by
  obtain ⟨a,rfl⟩ := (P.eval S.X₃).surjective x
  rw [← P.natural]
  change ((Ext.mk₀ ((P.eval S.X₃).symm _)).comp ex.extClass (zero_add 1)).comp
    (Ext.mk₀ f.τ₁) (add_zero 1) =
    (Ext.mk₀ ((P.eval S.X₃).symm _)).comp ex.extClass (zero_add 1)
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply,Ext.comp_assoc_of_third_deg_zero,
    ex.extClass_naturality ex f,Ext.mk₀_comp_mk₀_assoc]

end
end ACSP.Inversion.ProjectivePair.Cech
