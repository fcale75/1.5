import ACSP.FrameStabilizer

/-! # Simple connectedness of the definite and one-negative quaternionic groups -/
namespace ACSP.Arithmetic.RealIsometries
noncomputable section
open Hermitian Hermitian.QuaternionModel LocalIsometry Module Topology Set Filter
variable {D : Type} [NormedRing D] [StarRing D] [NormedAlgebra ℝ D]
    {I : Type} [Fintype I] [DecidableEq I]
    (B : QuaternionModel ℝ D) (d : I → ℝˣ)
local notation "V" => (I → D)
local notation "H" => B.hermitian d
local notation "G" => LocalIsometry B d
local notation "basis" => Pi.basisFun D I
variable [ContinuousStar D] [FiniteDimensional ℝ D] [CompleteSpace D]
    (ha : B.a < 0) (hb : B.b < 0)

include ha hb in
theorem definite_frame (S : Finset I) (pos : ∀ j ∈ S, 0 < (d j).val) :
    SimplyConnectedSpace (fixedOutside B d S) := by
  induction S using Finset.induction_on with
  | empty => exact empty_frame B d
  | @insert j S hj ih =>
    let i : (insert j S : Finset I) := ⟨j,Finset.mem_insert_self _ _⟩
    apply erase_axis B d (insert j S) i
    · exact positive_shell B _ i (fun k => pos k.val k.property) ha hb
    change SimplyConnectedSpace (fixedOutside B d ((insert j S).erase j))
    rw [Finset.erase_insert hj]
    exact ih (fun k hk => pos k (Finset.mem_insert_of_mem hk))

include ha hb in
theorem definite_group (pos : ∀ j, 0 < (d j).val) : SimplyConnectedSpace G := by
  have := definite_frame B d ha hb Finset.univ (fun j _ => pos j)
  exact (full_frame B d).toHomotopyEquiv.simplyConnectedSpace

include ha hb in
theorem one_negative_group (j : I) (neg : (d j).val < 0)
    (pos : ∀ k, k ≠ j → 0 < (d k).val) : SimplyConnectedSpace G := by
  apply (full_frame B d).toHomotopyEquiv.simplyConnectedSpace_iff.mpr
  let i : (Finset.univ : Finset I) := ⟨j,Finset.mem_univ _⟩
  apply erase_axis B d Finset.univ i
  · exact negative_shell B _ i (fun k ne => pos k.val (fun e => ne (Subtype.ext e))) neg ha hb
  exact definite_frame B d ha hb _ (fun k hk => pos k (Finset.mem_erase.mp hk).1)

end
end ACSP.Arithmetic.RealIsometries
