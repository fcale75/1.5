import ChartPowers
import CoverVanish

/-! # From positive degrees on the section diagram to sheaf cohomology -/
namespace ACSP.Polarization.Finiteness
open AlgebraicGeometry CategoryTheory TopologicalSpace CategoryTheory.Limits
open Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem PointFrames
noncomputable section
set_option maxHeartbeats 2200000
variable {X : Scheme.{0}} {L H : X.Modules} [AlgebraicGeometry.IsIntegral X]
    {ι : Type} [Fintype ι] [DecidableEq ι] {k : Type} [Field k] [CharP k 2]
    {p : X ⟶ Spec (CommRingCat.of k)}
    [IsAffineHom (pullback.diagonal (terminal.from X))]

namespace LineCover
open CoverComplex

theorem vanish (D : LineCover H L ι) (o : ι)
    [Algebra k X.functionField]
    (hk : ∀ c : k, algebraMap k X.functionField c = (fieldMap p) c)
    (l : locallyFreeOne L) (n : ℕ)
    (ex : Diagram.cycles (D.diagram o hk) (n+1) ≤ Diagram.boundaries (D.diagram o hk) (n+1)) :
    Subsingleton (sheafCohomology L (n+1)) := by
  apply (forgetGroup p L _).subsingleton_congr.mp
  apply sheaf_zero p D.U D.cover D.affine n l.acyclic
  intro x hx
  have b := D.compare_bounds o hk (n+1)
  rw [ite_eq_right (Nat.succ_ne_zero n)] at b
  obtain ⟨y,hy,e⟩ := b (ex (D.compare_cycles o hk (n+1) ⟨x,hx,rfl⟩))
  exact (D.compare_injective o hk e) ▸ hy

variable {A : Type} [AddCommGroup A] (Q : PicardSystem X A) (a b : A)
    (D : LineCover (Q.rep a) (Q.rep b) ι) (o : ι)

include D o in
theorem high (p : X ⟶ Spec (CommRingCat.of k)) [IsProper p] (n : ℕ) :
    ∃ j : ℕ, ∀ m ≥ j, Subsingleton (sheafCohomology (Q.rep (m • a + b)) (n+1)) := by
  let := (fieldMap p).hom.toAlgebra
  have hk : ∀ c : k, algebraMap k X.functionField c = (fieldMap p) c := fun _ => rfl
  have t := (D.chart_diagram o hk (Q.line b)).coherent
  obtain ⟨j,hj⟩ := t.high_twist o (n+1) (Nat.succ_pos _)
  refine ⟨j,fun m hm => ?_⟩
  obtain ⟨C,hC⟩ := powers_twist Q a b D o hk m
  apply C.vanish o hk (Q.line _) n
  unfold Diagram.cycles Diagram.boundaries
  rw [Diagram.Twist.same_cochains hC (n+2),Diagram.Twist.same_cochains hC (n+1)]
  exact hj m hm

end LineCover
end
end ACSP.Polarization.Finiteness
