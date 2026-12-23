import ACSP.ChartIntersections
import ACSP.ChartDenominators
import ACSP.DiagramField

namespace ACSP.Polarization.Finiteness
open AlgebraicGeometry CategoryTheory TopologicalSpace
open Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem PointFrames
noncomputable section
set_option maxHeartbeats 1800000
variable {X : Scheme.{0}} {L H : X.Modules} {U V : X.Opens}
    {B : Type} [AddCommGroup B] {Q : PicardSystem X B} {a : B}

variable [AlgebraicGeometry.IsIntegral X] {ι : Type} {W : ι → X.Opens}

namespace LineCover
variable (D : LineCover H L ι) (o : ι)
attribute [local instance] LineCover.ne

variable {k : Type} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}
    [Algebra k X.functionField]
    (hk : ∀ c : k, algebraMap k X.functionField c = (fieldMap p) c)

attribute [local instance] patch_ne
open CategoryTheory.Limits

def diagram (J : Finset ι) : Submodule k X.functionField := D.space o hk (patch D.U J)

variable [DecidableEq ι] [IsAffineHom (pullback.diagonal (terminal.from X))]

theorem chart_diagram [IsProper p] (l : locallyFreeOne L) :
    Diagram.FieldCharts (D.u o) k (D.diagram o hk) where
  regular := D.u_ne o
  mono := fun _ _ sub => D.space_anti o hk (patch_anti D.U sub)
  mul := by
    intro J i hi j x hx
    have h := patch_le D.U hi
    have a := D.space_mul o hk (X.presheaf.map (homOfLE h).op (D.ratio i j)) x hx
    rw [germ_res,D.ratio_germ o] at a
    exact a
  clear := by
    intro J i hi j x hx
    have h := patch_le D.U hi
    let f := X.presheaf.map (homOfLE h).op (D.ratio i j)
    have e : patch D.U (insert j J) = X.basicOpen f := by
      unfold f
      rw [patch_insert,Scheme.basicOpen_res,D.basic,← inf_assoc,inf_eq_left.mpr h]
    have a := D.space_clear o hk l (patch_affine D.U D.affine ⟨i,hi⟩) f e x hx
    unfold f at a
    rw [germ_res,D.ratio_germ o] at a
    exact a
  finite := by
    intro i
    have eq : D.diagram o hk {i} = D.space o hk (D.U i) := by
      apply le_antisymm
      · exact D.space_anti o hk (patch_one _ _).ge
      · exact D.space_anti o hk (patch_one _ _).le
    rw [eq]
    exact D.finite_sections o hk i

theorem finite_cech [Fintype ι] [Nonempty ι] [CharP k 2] [IsProper p] (l : locallyFreeOne L)
    (n : ℕ) : Diagram.small (D.diagram o hk) n :=
  (D.chart_diagram o hk l).finite_cech n

end LineCover
end
end ACSP.Polarization.Finiteness
