import ACSP.HorosphereFiber

/-! # Connectedness of a fixed height in the real group -/
namespace ACSP.Arithmetic.RealIsometries
noncomputable section
open Hermitian Hermitian.QuaternionModel LocalIsometry Module Topology Set
variable {D : Type} [NormedRing D] [StarRing D] [NormedAlgebra ℝ D]
    {I : Type} [Fintype I] (B : QuaternionModel ℝ D) (d : I → ℝˣ)
local notation "V" => (I → D)
local notation "H" => B.hermitian d
local notation "G" => LocalIsometry B d
local notation "basis" => Pi.basisFun D I
local notation "j" => algebraMap ℝ D
variable [DecidableEq I] (i : I)
    [FiniteDimensional ℝ D] [ContinuousStar D] [CompleteSpace D]
    (ha : B.a < 0) (hb : B.b < 0) (pos : ∀ k, k ≠ i → 0 < (d k).val)
local notation "π" => axisImage B d i
local notation "X" => shell B d i

omit [ContinuousStar D] [CompleteSpace D] [FiniteDimensional ℝ D] in
theorem height_pair (x : V) (g : G) :
    norm B ((H).h x (π g).val) = norm B (act g⁻¹ x i) * norm B (j (d i).val) := by
  have a : (H).h x (π g).val = (H).h (act g⁻¹ x) (basis i) := by
    have b := (model B d g).property (act g⁻¹ x) (basis i)
    change (H).h (act g (act g⁻¹ x)) (act g (basis i)) = _ at b
    rw [act_inv] at b
    exact b
  rw [a,pair_axis,IntegralRows.norm_product]

include ha hb pos in
theorem horosphere (r : ℝ) (pr : 0 < r) (x : V) (xx : (H).h x x = 0) :
    IsPreconnected {g : G | norm B (act g x i) = r} := by
  have : Nontrivial D := B.equiv.symm.injective.nontrivial
  have p := norm_positive B ha hb (j (d i).val) ((map_ne_zero j).mpr (d i).ne_zero)
  let S := {g : G | norm B (act g x i) = r}
  apply isPreconnected_of_forall_pair
  intro g hg h hh
  have path : JoinedIn S g h := by
    have a (k : G) (m : k ∈ S) :
        norm B ((H).h x (π k⁻¹).val) = r * norm B (j (d i).val) := by
      rw [height_pair,inv_inv,show norm B (act k x i) = r from m]
    have q := (lift_level B d i ha hb pos x xx _ (mul_pos pr p) (a g hg) (a h hh)).map
      continuous_inv.continuousOn
    rw [inv_inv,inv_inv] at q
    refine q.mono ?_
    rintro _ ⟨k,hk,rfl⟩
    change norm B ((H).h x (π k).val) = _ at hk
    rw [height_pair] at hk
    exact mul_right_cancel₀ p.ne' hk
  exact ⟨pathComponentIn S g,pathComponentIn_subset,mem_pathComponentIn_self hg,path,
    (isPathConnected_pathComponentIn hg).isConnected.isPreconnected⟩

end
end ACSP.Arithmetic.RealIsometries
