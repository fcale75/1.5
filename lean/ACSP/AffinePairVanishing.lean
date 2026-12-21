import ACSP.AffinePairSurjection

/-! # The two-open criterion for vanishing in all positive degrees -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace
open TopCat Opposite TopCat.Presheaf
noncomputable section
variable {X : Scheme.{0}} {U V W : X.Opens}

open CategoryTheory.Abelian CategoryTheory.Limits

theorem affinePairs.vanish {F : TopCat.Sheaf AddCommGrpCat.{0} X}
    [HasExt.{1} (TopCat.Sheaf AddCommGrpCat.{0} X)] (h : affinePairs F)
    (aff : IsAffineOpen U) (n : ℕ) :
    Subsingleton (Ext.{1} (openObject (X := X) U).A F (n+1)) := by
  let P := openObject (X := X) U
  induction n generalizing F with
  | zero =>
    let S := ShortComplex.mk _ _ (cokernel.condition (Injective.ι F))
    have ex : S.ShortExact := {
      exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel (Injective.ι F)) }
    have : Injective S.X₂ := Injective.injective_under F
    apply subsingleton_of_forall_eq 0
    intro x
    obtain ⟨y,rfl⟩ := Ext.covariant_sequence_exact₁ P.A ex x (Ext.eq_zero_of_injective _) rfl
    obtain ⟨a,rfl⟩ := (Ext.mk₀_bijective P.A S.X₃).2 y
    obtain ⟨b,rfl⟩ := P.lift (h.onto ex aff) a
    rw [← Ext.mk₀_comp_mk₀_assoc,ex.comp_extClass,Ext.comp_zero]
  | succ n ih =>
    let S := ShortComplex.mk _ _ (cokernel.condition (Injective.ι F))
    have ex : S.ShortExact := {
      exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel (Injective.ι F)) }
    have : Injective S.X₂ := Injective.injective_under F
    have : TopCat.Sheaf.IsFlasque S.X₂ := injective_flasque _
    apply subsingleton_of_forall_eq 0
    intro x
    obtain ⟨y,rfl⟩ := Ext.covariant_sequence_exact₁ P.A ex x (Ext.eq_zero_of_injective _) rfl
    rw [(ih (h.quotient ex)).elim y 0,Ext.zero_comp]

theorem affineAcyclic_of_pairs {M : X.Modules}
    (h : affinePairs ((additiveSheaf X).obj M)) : affineAcyclic M := by
  let _ : HasExt.{1} (TopCat.Sheaf AddCommGrpCat.{0} X) := HasExt.standard _
  exact fun _ aff n => h.vanish aff n

end
end ACSP.Inversion.ProjectivePair.Cech

