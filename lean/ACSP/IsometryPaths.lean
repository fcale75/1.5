import ACSP.IsometryQuotient
import ACSP.PathTube

/-! # Local path connectedness of the real quaternionic isometry groups -/
namespace ACSP.Arithmetic
open Hermitian Hermitian.QuaternionModel Topology Filter Set
noncomputable section
namespace IsometryPath
variable {D I : Type} [NormedRing D] [StarRing D] [NormedAlgebra ℝ D]
    [FiniteDimensional ℝ D] [Fintype I] [DecidableEq I]
    {B : QuaternionModel ℝ D} {d : I → ℝˣ}
local notation "V" => (I → D)
local notation "G" => LocalIsometry B d
local notation "H" => B.hermitian d
local notation "E" => (V →L[ℝ] V)
open LocalIsometry

variable {X : Type} [TopologicalSpace X] {g : X → LocalIsometry B d} {a b : X → ℝ}

set_option backward.isDefEq.respectTransparency false in
theorem good_open (cg : Continuous g) (ca : Continuous a) (cb : Continuous b) :
    IsOpen {t | good (g t) (a t) (b t)} := by
  have : CompleteSpace D := FiniteDimensional.complete ℝ D
  exact ((Units.isOpen (R := E)).preimage (op_continuous cg ca cb)).inter
    ((Units.isOpen (R := E)).preimage (op_continuous cg cb ca))

set_option backward.isDefEq.respectTransparency false in
theorem quotient_continuous (cg : Continuous g) (ca : Continuous a) (cb : Continuous b) :
    ContinuousOn (fun t => quotient (g t) (a t) (b t)) {t | good (g t) (a t) (b t)} := by
  have : CompleteSpace D := FiniteDimensional.complete ℝ D
  intro t h
  apply ContinuousAt.continuousWithinAt
  apply (LocalIsometry.inducing B d).continuousAt_iff.mpr
  apply continuousAt_pi.mpr
  intro x
  have inv : ContinuousAt Ring.inverse (op (g t) (a t) (b t)) := by
    obtain ⟨u,hu⟩ := h.1
    rw [← hu]
    exact NormedRing.inverse_continuousAt (R := E) u
  have c : ContinuousAt (fun t => quotientOp (g t) (a t) (b t)) t :=
    (op_continuous cg cb ca).continuousAt.clm_comp
      (inv.comp (f := fun y => op (g y) (a y) (b y)) (op_continuous cg ca cb).continuousAt)
  apply (c.clm_apply (continuousAt_const (y := x))).congr_of_eventuallyEq
  filter_upwards [(good_open cg ca cb).mem_nhds h] with y hy
  exact quotient_apply hy x

def left (t : unitInterval) : ℝ := (1+t.val)/2
def right (t : unitInterval) : ℝ := (1-t.val)/2

theorem locally_connected [ContinuousStar D] (B : QuaternionModel ℝ D) (d : I → ℝˣ) :
    LocallyPathConnectedSpace (LocalIsometry B d) := by
  have cl : Continuous left := (continuous_const.add continuous_subtype_val).div_const _
  have cr : Continuous right := (continuous_const.sub continuous_subtype_val).div_const _
  have sum (t : unitInterval) : left t + right t = 1 := by unfold left right; ring
  apply path_tube (fun p => quotient p.1 (left p.2) (right p.2))
    (fun t => quotient_center (sum t)) _
    (good_open continuous_fst (cl.comp continuous_snd) (cr.comp continuous_snd)) _
    (quotient_continuous continuous_fst (cl.comp continuous_snd) (cr.comp continuous_snd))
  · intro g h
    change good g (left 0) (right 0) at h
    change quotient g (left 0) (right 0) = 1
    have e : right 0 = left 0 := by simp [left,right]
    rw [e] at h ⊢
    exact quotient_start g _ h
  · intro g h
    change good g (left 1) (right 1) at h
    change quotient g (left 1) (right 1) = g
    have a : left 1 = 1 := by norm_num [left]
    have b : right 1 = 0 := by simp [right]
    rw [a,b] at h ⊢
    exact quotient_finish g h
  · intro t
    change good (1 : LocalIsometry B d) (left t) (right t)
    simp [good,op_one _ _ (sum t),op_one _ _ ((add_comm _ _).trans (sum t))]

end IsometryPath
end
end ACSP.Arithmetic
