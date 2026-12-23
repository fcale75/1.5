import ChartTensor
import TwistResolution

/-! # Identifying a twist by m sections with the diagram in degree m -/
namespace ACSP.Polarization.Finiteness
open AlgebraicGeometry CategoryTheory TopologicalSpace
open Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem PointFrames
noncomputable section
set_option maxHeartbeats 2000000
variable {X : Scheme.{0}} {L H N : X.Modules}
    [AlgebraicGeometry.IsIntegral X] {ι : Type} [Fintype ι] [DecidableEq ι]

namespace LineCover
variable {A : Type} [AddCommGroup A] (Q : PicardSystem X A) (a b : A)
    (D : LineCover (Q.rep a) (Q.rep b) ι) (o : ι)
attribute [local instance] LineCover.ne patch_ne
variable {k : Type} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}
    [Algebra k X.functionField]
    (hk : ∀ c : k, algebraMap k X.functionField c = (fieldMap p) c)

omit [Fintype ι] [DecidableEq ι] in
theorem powers (m : ℕ) :
    ∃ C : LineCover (Q.rep a) (Q.rep (m • a + b)) ι, C.u o = D.u o ∧
      ∀ (J : Finset ι) (i : ι), i ∈ J → ∀ x : X.functionField,
        x ∈ C.diagram o hk J ↔ ∃ y ∈ D.diagram o hk J, D.u o i ^ m * y = x := by
  induction m with
  | zero =>
    rw [zero_smul,zero_add]
    exact ⟨D,rfl,fun J _ _ x => by simp⟩
  | succ m ih =>
    obtain ⟨C,hu,h⟩ := ih
    rw [succ_nsmul,add_comm (m • a),add_assoc]
    let T := Q.product a (m • a + b)
    refine ⟨C.raise T,hu,fun J i hi x => ?_⟩
    rw [C.raised_chart o T hk hi,hu]
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨z,hz,rfl⟩ := (h J i hi y).mp hy
      exact ⟨z,hz,by rw [pow_succ',mul_assoc]⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨_,(h J i hi _).mpr ⟨z,hz,rfl⟩,by rw [pow_succ',mul_assoc]⟩

open CategoryTheory.Limits Diagram
variable [IsAffineHom (pullback.diagonal (terminal.from X))] [IsProper p]

theorem powers_twist (m : ℕ) :
    ∃ C : LineCover (Q.rep a) (Q.rep (m • a + b)) ι,
      ∀ J : Finset ι, J.Nonempty → C.diagram o hk J =
        (ratios (D.u o) k (D.u_ne o)).twist (D.diagram o hk) o m J := by
  obtain ⟨C,_,h⟩ := powers Q a b D o hk m
  refine ⟨C,fun J hJ => ?_⟩
  obtain ⟨i,hi⟩ := hJ
  have c := (D.chart_diagram o hk (Q.line b)).coherent
  rw [Action.twist_chart c.stable o m hi]
  ext x
  rw [h J i hi,Submodule.mem_map]
  have ref : D.u o o = 1 := Generic.read_reference D.sections o
  simp only [ratios_power _ (D.u_ne o),ref,div_one]

end LineCover
end
end ACSP.Polarization.Finiteness
