import ACSP.CechAcyclicShift

/-! # Acyclicity of the kernel of a map onto a flasque sheaf

The degree-one case uses surjectivity on sections. In higher
degrees it suffices that the quotient is flasque.
-/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace
noncomputable section
open CategoryTheory.Abelian Limits
variable {X : TopCat.{0}} {U : Opens X} (P : SectionObject U)
    {S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{0} X)}
    [HasExt.{1} (TopCat.Sheaf AddCommGrpCat.{0} X)]

theorem SectionObject.kernel_acyclic (h : S.ShortExact) [TopCat.Sheaf.IsFlasque S.X₃]
    (onto : Function.Surjective (S.g.hom.app (.op U)))
    (n : ℕ) (mid : Subsingleton (Ext.{1} P.A S.X₂ (n+1))) :
    Subsingleton (Ext.{1} P.A S.X₁ (n+1)) := by
  apply subsingleton_of_forall_eq 0
  intro x
  obtain ⟨y,rfl⟩ := Ext.covariant_sequence_exact₁ P.A h x (mid.elim _ _) rfl
  cases n with
  | zero =>
    obtain ⟨a,rfl⟩ := (Ext.mk₀_bijective P.A S.X₃).2 y
    obtain ⟨b,rfl⟩ := P.lift onto a
    rw [← Ext.mk₀_comp_mk₀_assoc,h.comp_extClass,Ext.comp_zero]
  | succ m =>
    rw [(P.acyclic S.X₃ m).elim y 0,Ext.zero_comp]

attribute [local instance] hasExtOn

theorem affine_kernel {Y : Scheme.{0}} {R : ShortComplex Y.Modules}
    (ex : R.ShortExact) [TopCat.Presheaf.IsFlasque R.X₃.presheaf]
    (onto : ∀ V : Y.Opens, IsAffineOpen V → Function.Surjective (R.g.app V))
    (mid : affineAcyclic R.X₂) : affineAcyclic R.X₁ := by
  intro V a n
  have : TopCat.Sheaf.IsFlasque (R.map (additiveSheaf Y)).X₃ :=
    inferInstanceAs (TopCat.Presheaf.IsFlasque R.X₃.presheaf)
  let P := openObject (X := Y) V
  exact P.kernel_acyclic (additive_exact ex) (onto V a) n (mid V a n)

end
end ACSP.Inversion.ProjectivePair.Cech

