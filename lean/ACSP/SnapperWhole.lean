import ACSP.SnapperThree
namespace ACSP.Polarization.Snapper
open AlgebraicGeometry CategoryTheory TopologicalSpace Order
open Inversion.ProjectivePair Cech Cech.LocalFrameMap
noncomputable section
set_option maxHeartbeats 2200000

open CategoryTheory.Abelian
variable {T : TopCat.{0}} [HasExt.{1} (TopCat.Sheaf AddCommGrpCat.{0} T)]
    {U : Opens T} (P Q : SectionObject U)

omit [HasExt.{1} (TopCat.Sheaf AddCommGrpCat.{0} T)] in
theorem section_retract : ∃ (u : P.A ⟶ Q.A) (v : Q.A ⟶ P.A), v ≫ u = 𝟙 Q.A := by
  let u := (P.eval Q.A).symm (Q.eval Q.A (𝟙 _))
  let v := (Q.eval P.A).symm (P.eval P.A (𝟙 _))
  refine ⟨u,v,(Q.eval Q.A).injective ?_⟩
  rw [Q.natural]
  unfold v
  rw [Equiv.apply_symm_apply,← P.natural,Category.id_comp]
  exact (P.eval Q.A).apply_symm_apply _

theorem section_vanish (F : TopCat.Sheaf AddCommGrpCat.{0} T) (n : ℕ)
    (h : Subsingleton (Ext.{1} P.A F n)) : Subsingleton (Ext.{1} Q.A F n) := by
  obtain ⟨u,v,eq⟩ := section_retract P Q
  have z (x : Ext.{1} Q.A F n) : x = 0 := by
    have hz := h.elim ((Ext.mk₀ u).comp x (zero_add n)) 0
    have hv := congrArg (fun y => (Ext.mk₀ v).comp y (zero_add n)) hz
    rw [Ext.mk₀_comp_mk₀_assoc,eq,Ext.mk₀_id_comp,Ext.comp_zero] at hv
    exact hv
  exact ⟨fun x y => (z x).trans (z y).symm⟩

end
end ACSP.Polarization.Snapper
