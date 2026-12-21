import ACSP.QuaternionPlaces
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# A norm criterion for the Hamilton algebra

Use the basis 1, z, j, zj with z = (-1 + I + J + K)/2 and j = I - J.
Then z is a primitive cube root of unity, j² = -2 and j conjugates
z to its inverse. The binary norm is the norm of a + bz. The forward
coordinate map below includes an overall factor of two.
-/
namespace ACSP.LocalHamilton
open scoped Quaternion
noncomputable section

variable {R K : Type} [CommRing R] [Field K]

def binary (a b : R) := a^2 - a*b + b^2

theorem binary_swap (a b : R) : binary a b = binary b a := by
  unfold binary
  ring

theorem binary_scale (a b c : R) : binary (c*a) (c*b) = c^2 * binary a b := by
  unfold binary
  ring

theorem binary_map {S : Type} [CommRing S] (φ : R →+* S) (a b : R) :
    φ (binary a b) = binary (φ a) (φ b) := by
  simp only [binary,map_add,map_sub,map_pow,map_mul]

theorem norm_criterion :
    NoZeroDivisors ℍ[K,-1,-1] ↔
      ∀ a b c d : K, a^2 + b^2 + c^2 + d^2 = 0 → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  change NoZeroDivisors ℍ[K] ↔ _
  constructor
  · intro h a b c d eq
    let q : ℍ[K] := ⟨a,b,c,d⟩
    have hn : Quaternion.normSq q = 0 := (Quaternion.normSq_def' q).trans eq
    have hz : q * star q = 0 := by rw [Quaternion.self_mul_star,hn,Quaternion.coe_zero]
    have zero : q = 0 :=
      (eq_zero_or_eq_zero_of_mul_eq_zero hz).elim id (fun e => star_eq_zero.mp e)
    exact ⟨congrArg QuaternionAlgebra.re zero,congrArg QuaternionAlgebra.imI zero,
      congrArg QuaternionAlgebra.imJ zero,congrArg QuaternionAlgebra.imK zero⟩
  intro h
  have anis (q : ℍ[K]) (e : Quaternion.normSq q = 0) : q = 0 := by
    rw [Quaternion.normSq_def'] at e
    obtain ⟨a,b,c,d⟩ := h _ _ _ _ e
    exact Quaternion.ext _ _ a b c d
  constructor
  intro x y eq
  exact (mul_eq_zero.mp (show Quaternion.normSq x * Quaternion.normSq y = 0 by
    rw [← map_mul,eq,map_zero])).imp (anis x) (anis y)

def Anisotropic (R : Type) [CommRing R] : Prop :=
  ∀ a b c d : R, binary a b + 2 * binary c d = 0 → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0

theorem criterion [CharZero K] : NoZeroDivisors ℍ[K,-1,-1] ↔ Anisotropic K := by
  rw [norm_criterion]
  constructor
  · intro h a b c d e
    unfold binary at e
    obtain ⟨w,x,y,z⟩ := h (2*a-b) (b+2*c) (b-2*c+2*d) (b-2*d) (by linear_combination 4*e)
    have hb : b = 0 := by linear_combination (x + y + z) / 3
    exact ⟨by linear_combination (w + hb) / 2,hb,by linear_combination (x - hb) / 2,
      by linear_combination (hb - z) / 2⟩
  intro h w x y z e
  let b := (x+y+z)/3
  obtain ⟨ha,hb,hc,hd⟩ := h ((w+b)/2) b ((x-b)/2) ((b-z)/2) (by
    unfold binary b
    linear_combination e / 4)
  exact ⟨by linear_combination 2*ha - hb,by linear_combination 2*hc + hb,
    by unfold b at *; linear_combination hb - 2*hc + 2*hd,by linear_combination hb - 2*hd⟩

end
end ACSP.LocalHamilton
