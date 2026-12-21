import ACSP.CechSectionObject

/-! # Vanishing of positive cohomology for flasque sheaves, on every open -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace
noncomputable section
open CategoryTheory.Abelian Limits
variable {X : TopCat.{0}}

variable {U : Opens X} (P : SectionObject U)
    {S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{0} X)}
    [HasExt.{1} (TopCat.Sheaf AddCommGrpCat.{0} X)]

theorem SectionObject.onto (h : S.ShortExact) (zero : Subsingleton (Ext.{1} P.A S.X₁ 1)) :
    Function.Surjective (S.g.hom.app (.op U)) := by
  intro x
  let a := (P.eval S.X₃).symm x
  obtain ⟨b,hb⟩ := Ext.covariant_sequence_exact₃ P.A h (Ext.mk₀ a) (show 0+1=1 from rfl)
    (zero.elim _ _)
  obtain ⟨g,rfl⟩ := (Ext.mk₀_bijective P.A S.X₂).2 b
  rw [Ext.mk₀_comp_mk₀] at hb
  have eq := (Ext.mk₀_bijective P.A S.X₃).1 hb
  exact ⟨P.eval S.X₂ g,by rw [← P.natural,eq]; exact Equiv.apply_symm_apply _ _⟩

theorem SectionObject.shift (h : S.ShortExact) (n : ℕ)
    (mid : Subsingleton (Ext.{1} P.A S.X₂ n)) (high : Subsingleton (Ext.{1} P.A S.X₁ (n+1))) :
    Subsingleton (Ext.{1} P.A S.X₃ n) := by
  apply subsingleton_of_forall_eq 0
  intro x
  obtain ⟨y,rfl⟩ := Ext.covariant_sequence_exact₃ P.A h x rfl (high.elim _ _)
  rw [mid.elim y 0,Ext.zero_comp]

theorem SectionObject.acyclic (F : TopCat.Sheaf AddCommGrpCat.{0} X)
    [TopCat.Sheaf.IsFlasque F] (n : ℕ) : Subsingleton (Ext.{1} P.A F (n+1)) := by
  induction n generalizing F with
  | zero =>
    let S := ShortComplex.mk _ _ (cokernel.condition (Injective.ι F))
    have ex : S.ShortExact := {
      exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel (Injective.ι F)) }
    have : TopCat.Sheaf.IsFlasque S.X₁ := ‹TopCat.Sheaf.IsFlasque F›
    have epi := TopCat.Sheaf.IsFlasque.epi_of_shortExact (U := U) ex
    have : Injective S.X₂ := Injective.injective_under F
    apply subsingleton_of_forall_eq 0
    intro x
    obtain ⟨y,rfl⟩ := Ext.covariant_sequence_exact₁ P.A ex x (Ext.eq_zero_of_injective _) rfl
    obtain ⟨a,rfl⟩ := (Ext.mk₀_bijective P.A S.X₃).2 y
    obtain ⟨b,rfl⟩ := P.lift ((AddCommGrpCat.epi_iff_surjective _).mp epi) a
    rw [← Ext.mk₀_comp_mk₀_assoc,ex.comp_extClass,Ext.comp_zero]
  | succ n ih =>
    let S := ShortComplex.mk _ _ (cokernel.condition (Injective.ι F))
    have ex : S.ShortExact := {
      exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel (Injective.ι F)) }
    have : TopCat.Sheaf.IsFlasque S.X₁ := ‹TopCat.Sheaf.IsFlasque F›
    have : Injective S.X₂ := Injective.injective_under F
    have : TopCat.Sheaf.IsFlasque S.X₂ := injective_flasque _
    have : TopCat.Sheaf.IsFlasque S.X₃ := TopCat.Sheaf.IsFlasque.of_shortExact_of_isFlasque₁₂ ex
    apply subsingleton_of_forall_eq 0
    intro x
    obtain ⟨y,rfl⟩ := Ext.covariant_sequence_exact₁ P.A ex x (Ext.eq_zero_of_injective _) rfl
    rw [(ih S.X₃).elim y 0,Ext.zero_comp]

end
end ACSP.Inversion.ProjectivePair.Cech
