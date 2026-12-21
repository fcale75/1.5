import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Subgroup.Center

/-! # Commutators above a subgroup on which conjugation acts by fourth powers -/
namespace ACSP.Kernel
open scoped commutatorElement
noncomputable section
variable {G E : Type} [Group G] [Group E]

variable {p : E →* G} (cen : p.ker ≤ Subgroup.center E)

include cen
theorem commutator_lifts {x y x' y' : E} (a : p x = p x') (b : p y = p y') :
    ⁅x,y⁆ = ⁅x',y'⁆ := by
  have l : x⁻¹*x' ∈ p.ker := by rw [MonoidHom.mem_ker,map_mul,map_inv,a,inv_mul_cancel]
  have r : y⁻¹*y' ∈ p.ker := by rw [MonoidHom.mem_ker,map_mul,map_inv,b,inv_mul_cancel]
  have s : ⁅x⁻¹*x',y⁆ = 1 := commutatorElement_eq_one_iff_mul_comm.mpr
    (Subgroup.mem_center_iff.mp (cen l) y).symm
  have t : ⁅x',y⁻¹*y'⁆ = 1 := commutatorElement_eq_one_iff_mul_comm.mpr
    (Subgroup.mem_center_iff.mp (cen r) x')
  calc
    _ = ⁅x*(x⁻¹*x'),y⁆ := by
      rw [commutatorElement_mul_left_eq_conj_mul,s,mul_one,mul_inv_cancel,one_mul]
    _ = ⁅x',y*(y⁻¹*y')⁆ := by
      rw [mul_inv_cancel_left,commutatorElement_mul_right_eq_mul_conj,t,mul_one,mul_inv_cancel_right]
    _ = _ := by rw [mul_inv_cancel_left]

theorem central_commutator {x y : E} (c : Commute (p x) (p y)) (z : E) :
    Commute z ⁅x,y⁆ := by
  apply Subgroup.mem_center_iff.mp
  apply cen
  rw [MonoidHom.mem_ker,map_commutatorElement,commutatorElement_eq_one_iff_commute]
  exact c

/-- Conjugation preserves the commutator upstairs, but fourth
powers raise it to the sixteenth power. -/
theorem fourth_commutator {x y d : E} (c : Commute (p x) (p y))
    (hx : p d * p x * (p d)⁻¹ = (p x)^4)
    (hy : p d * p y * (p d)⁻¹ = (p y)^4) : ⁅x,y⁆^15 = 1 := by
  have h := central_commutator cen c
  have a : p (d*x*d⁻¹) = p (x^4) := by rw [map_mul,map_mul,map_inv,hx,map_pow]
  have b : p (d*y*d⁻¹) = p (y^4) := by rw [map_mul,map_mul,map_inv,hy,map_pow]
  have u : Commute y ⁅x^4,y⁆ := by
    rw [← (h x).commutatorElement_pow_left]
    exact (h y).pow_right _
  have eq := commutator_lifts cen a b
  rw [← conjugate_commutatorElement,(h d).eq,mul_inv_cancel_right,
    ← u.commutatorElement_pow_right,← (h x).commutatorElement_pow_left,← pow_mul] at eq
  apply mul_right_cancel (b := ⁅x,y⁆)
  rw [one_mul,← pow_succ]
  exact eq.symm

end
end ACSP.Kernel

