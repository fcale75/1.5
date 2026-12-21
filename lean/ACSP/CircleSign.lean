import ACSP.AbelianQuotient
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Tactic.IntervalCases

/-!
# From the rational circle to the real circle and back to a sign

The duality calculation uses locally constant rational-circle characters.
The Hochschild–Serre sequence in the paper uses continuous real-circle
characters. Only the inclusion of the former into the latter is needed.
-/
namespace ACSP.Kernel
open Topology Characters
noncomputable section
abbrev Circle := AddCircle (1 : ℝ)

def toCircle : Tor →+ Circle :=
  QuotientAddGroup.map (AddSubgroup.zmultiples (1 : ℚ)) (AddSubgroup.zmultiples (1 : ℝ))
    (Rat.castHom ℝ).toAddMonoidHom (by
      rw [AddSubgroup.zmultiples_le,AddSubgroup.mem_comap]
      change ((1:ℚ) : ℝ) ∈ AddSubgroup.zmultiples (1 : ℝ)
      rw [Rat.cast_one]
      exact AddSubgroup.mem_zmultiples _)

theorem toCircle_injective : Function.Injective toCircle := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z
  refine QuotientAddGroup.induction_on z ?_
  intro x h
  change ((x : ℝ) : Circle) = 0 at h
  obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff _).mp h
  apply (AddCircle.coe_eq_zero_iff _).mpr
  refine ⟨n,?_⟩
  rw [zsmul_eq_mul,mul_one] at hn ⊢
  exact_mod_cast hn

def half : Circle := ((1/2 : ℝ) : Circle)

theorem zero_or_half {z : Circle} (h : z+z = 0) : z = 0 ∨ z = half := by
  have hz : (2:ℕ) • z = 0 := by rw [two_smul,h]
  obtain ⟨m,lt,eq⟩ := (AddCircle.nsmul_eq_zero_iff (by decide : 0 < 2)).mp hz
  interval_cases m
  · left
    simpa using eq.symm
  right
  simpa [half] using eq.symm

open Classical in
def bit (z : Circle) : ZMod 2 := if z = 0 then 0 else 1

theorem bit_zero {z : Circle} : bit z = 0 ↔ z = 0 := by
  by_cases h : z = 0 <;> simp [bit,h]

theorem bit_add {x y : Circle} (hx : x+x = 0) (hy : y+y = 0) :
    bit (x+y) = bit x + bit y := by
  by_cases h : x = 0
  · simp [h,bit]
  by_cases k : y = 0
  · simp [k,bit]
  have e := ((zero_or_half hx).resolve_left h).trans ((zero_or_half hy).resolve_left k).symm
  rw [e,hy]
  simp [bit,k,show (1:ZMod 2) + 1 = 0 by decide]

theorem locally_constant_sign {A : Type*} [TopologicalSpace A] {f : A → Circle}
    (ct : Continuous f) (h : ∀ x, f x + f x = 0) : IsLocallyConstant f := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  by_cases h0 : f x = 0
  · by_cases hh : half = 0
    · exact Filter.Eventually.of_forall fun y => by simpa [hh,h0] using zero_or_half (h y)
    filter_upwards [ct.continuousAt.eventually_ne (show f x ≠ half by rw [h0]; exact Ne.symm hh)]
      with y ny
    exact ((zero_or_half (h y)).resolve_right ny).trans h0.symm
  filter_upwards [ct.continuousAt.eventually_ne h0] with y ny
  exact ((zero_or_half (h y)).resolve_left ny).trans ((zero_or_half (h x)).resolve_left h0).symm

end
end ACSP.Kernel
