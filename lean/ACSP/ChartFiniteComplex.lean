import ACSP.ChartComparison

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
open CoverComplex
variable [DecidableEq ι]

theorem compare_bounds (n : ℕ) :
    Diagram.boundaries (D.diagram o hk) n ≤
      (if n = 0 then (⊥ : Submodule k (family p D.U L)) else boundaries p D.U L n).map
        (D.compare o hk) := by
  rintro _ ⟨y,hy,rfl⟩
  cases n with
  | zero =>
    have ey : y = 0 := by
      funext J
      by_contra h
      obtain ⟨m,e⟩ := hy.2 J h
      have := Finset.card_pos.mpr m
      omega
    rw [ey,map_zero]
    exact Submodule.zero_mem _
  | succ n =>
    rw [← D.compare_faces o hk _ (Nat.succ_pos _)] at hy
    obtain ⟨z,hz,rfl⟩ := hy
    rw [ite_eq_right (Nat.succ_ne_zero n)]
    exact ⟨_,⟨z,hz,rfl⟩,D.compare_diff o hk z⟩

theorem compare_cycles (n : ℕ) :
    (cycles p D.U L (n+1)).map (D.compare o hk) ≤ Diagram.cycles (D.diagram o hk) n := by
  rintro _ ⟨y,hy,rfl⟩
  refine ⟨?_,show Diagram.diff (k := k) (D.compare o hk y) = 0 from ?_⟩
  · rw [← D.compare_faces o hk _ (Nat.succ_pos _)]
    exact ⟨_,hy.1,rfl⟩
  · rw [← D.compare_diff,show CoverComplex.diff p D.U L y = 0 from hy.2,map_zero]

open CategoryTheory.Limits

include o hk in
theorem finite_complex [Fintype ι] [CharP k 2] [IsProper p]
    [IsAffineHom (pullback.diagonal (terminal.from X))] (l : locallyFreeOne L)
    (n : ℕ) : CoverComplex.finite p D.U L n := by
  have : Nonempty ι := ⟨o⟩
  exact FiniteModulo.injective ((D.finite_cech o hk l n).mono (D.compare_cycles o hk n)
    (D.compare_bounds o hk n)) (D.compare_injective o hk)

end LineCover
end
end ACSP.Polarization.Finiteness
