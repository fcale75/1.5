import ACSP.DihedralSmallFirst

/-! # The part of the cohomology sequence used for evaluation -/
namespace ACSP.Inversion.ProjectivePair.Cech.FirstPull
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
noncomputable section
set_option maxHeartbeats 1800000
variable {X : TopCat.{0}} {S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{0} X)}
attribute [local instance] extFirst

theorem exact_boundary (e : S.ShortExact) (x : first S.X₁) :
    x.comp (Ext.mk₀ S.f) (add_zero 1) = 0 ↔ ∃ u, boundary e u = x := by
  constructor
  · intro h
    obtain ⟨b,rfl⟩ := Ext.covariant_sequence_exact₁ (wholeObject X).A e x h rfl
    obtain ⟨g,rfl⟩ := (Ext.mk₀_bijective (wholeObject X).A S.X₃).2 b
    refine ⟨(wholeObject X).eval S.X₃ g,?_⟩
    change (Ext.mk₀ (((wholeObject X).eval S.X₃).symm _)).comp e.extClass (zero_add 1) = _
    rw [Equiv.symm_apply_apply]
  rintro ⟨u,rfl⟩
  change ((Ext.mk₀ (((wholeObject X).eval S.X₃).symm u)).comp e.extClass
    (zero_add 1)).comp (Ext.mk₀ S.f) (add_zero 1) = 0
  rw [Ext.comp_assoc_of_third_deg_zero,e.extClass_comp,Ext.comp_zero]

theorem exact_after (e : S.ShortExact) [TopCat.Sheaf.IsFlasque S.X₃] (x : first S.X₂) :
    ∃ y : first S.X₁, y.comp (Ext.mk₀ S.f) (add_zero 1) = x :=
  Ext.covariant_sequence_exact₂ (wholeObject X).A e x (((wholeObject X).acyclic S.X₃ 0).elim _ _)

end
end ACSP.Inversion.ProjectivePair.Cech.FirstPull
