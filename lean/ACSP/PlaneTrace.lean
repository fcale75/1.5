import ACSP.PairScale
import ACSP.SelectPlane
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # The trace pairing on a quaternion subalgebra -/
namespace ACSP.Cayley.Composition
open QuaternionAlgebra
open scoped Quaternion
noncomputable section

variable {F O : Type} [Field F] [CharZero F] [NonAssocRing O] [Module F O] [StarRing O]
    [Nontrivial O] (C : Composition F O)

theorem re_add (x y : O) : C.re (x+y) = C.re x + C.re y := by
  apply mul_left_cancel₀ (two_ne_zero : (2 : F) ≠ 0)
  apply smul_left_injective F (one_ne_zero : (1 : O) ≠ 0)
  dsimp only
  rw [mul_add,add_smul,← C.trace,← C.trace,← C.trace,star_add,add_add_add_comm]

def realPart : O →ₗ[F] F where
  toFun := C.re
  map_add' := C.re_add
  map_smul' := C.re_smul

theorem pure_iff (x : O) : C.re x = 0 ↔ star x = -x := by
  constructor
  · intro e
    have h := C.trace x
    rw [e,mul_zero,zero_smul] at h
    exact eq_neg_of_add_eq_zero_right h
  intro h
  have e := C.trace x
  rw [h,add_neg_cancel] at e
  exact (mul_eq_zero.mp ((smul_eq_zero.mp e.symm).resolve_right one_ne_zero)).resolve_left
    two_ne_zero

def Nondegenerate : Prop := ∀ x, (∀ y, C.re (x * y) = 0) → x = 0

namespace Pair
variable {C} (P : C.Pair)
local notation "Q" => ℍ[F,P.a,P.b]

theorem re_map (x : Q) : C.re (P.map x) = x.re := by
  apply mul_left_cancel₀ (two_ne_zero : (2 : F) ≠ 0)
  apply smul_left_injective F (one_ne_zero : (1 : O) ≠ 0)
  dsimp only
  rw [← C.trace,← P.conjugation,← map_add,QuaternionAlgebra.self_add_star',P.scalar,zero_mul,add_zero]

omit [CharZero F] [Nontrivial O] in
theorem trace_detects (ha : P.a ≠ 0) (hb : P.b ≠ 0) {x : Q}
    (h : ∀ y : Q, (x*y).re = 0) : x = 0 := by
  obtain ⟨r,s,t,u⟩ := x
  have r0 : r = 0 := by simpa using h 1
  have s0 : s = 0 := by simpa [mk_mul_mk,ha] using h ⟨0,1,0,0⟩
  have t0 : t = 0 := by simpa [mk_mul_mk,hb] using h ⟨0,0,1,0⟩
  have u0 : u = 0 := by simpa [mk_mul_mk,ha,hb] using h ⟨0,0,0,1⟩
  rw [r0,s0,t0,u0]
  rfl

variable [IsScalarTower F O O] [SMulCommClass F O O]

def pairing : O →ₗ[F] Q →ₗ[F] F :=
  LinearMap.mk₂ F (fun z x => C.re (z * P.map x))
    (by intro x y z; rw [add_mul,C.re_add])
    (by intro a y z; rw [smul_mul_assoc,C.re_smul,smul_eq_mul])
    (by intro x y z; rw [map_add,mul_add,C.re_add])
    (by intro a y z; rw [map_smul,mul_smul_comm,C.re_smul,smul_eq_mul])

theorem trace_surjective (ha : P.a ≠ 0) (hb : P.b ≠ 0) :
    Function.Surjective (P.pairing.comp P.map) := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [Module.finrank_linearMap_self])).mp
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  apply P.trace_detects ha hb
  intro y
  rw [← P.re_map,P.product]
  exact LinearMap.congr_fun hx y

theorem zero_pair {z : O} (h : z ∈ P.pairing.ker) (x : Q) :
    C.re (z * P.map x) = 0 := LinearMap.congr_fun (LinearMap.mem_ker.mp h) x

theorem pure_normal {z : O} (h : z ∈ P.pairing.ker) : star z = -z := by
  apply (C.pure_iff _).mp
  simpa only [P.unital,mul_one] using P.zero_pair h 1

theorem exists_normal [FiniteDimensional F O] (dim : Module.finrank F O = 8)
    (nd : C.Nondegenerate) (ha : P.a ≠ 0) (hb : P.b ≠ 0) :
    ∃ z ∈ P.pairing.ker, C.norm z ≠ 0 := by
  by_contra! all
  have ne : P.pairing.ker ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [Module.finrank_linearMap_self,QuaternionAlgebra.finrank_eq_four,dim]
    decide
  obtain ⟨z,hz,nz⟩ := (Submodule.ne_bot_iff _).mp ne
  apply nz
  apply nd
  intro y
  obtain ⟨x,hx⟩ := P.trace_surjective ha hb (P.pairing y)
  have hw : y - P.map x ∈ P.pairing.ker := by
    rw [LinearMap.mem_ker,map_sub,← LinearMap.comp_apply,hx,sub_self]
  have t := C.cross (P.pure_normal hz) (P.pure_normal hw)
  rw [all z hz,all _ hw,all _ (P.pairing.ker.add_mem hz hw),add_zero,sub_zero,zero_smul] at t
  have u : C.re (z * (y - P.map x)) = 0 := by
    rw [C.pure_iff,star_mul,P.pure_normal hz,P.pure_normal hw,neg_mul, mul_neg, neg_neg]
    exact eq_neg_of_add_eq_zero_right t
  rw [← sub_add_cancel y (P.map x),mul_add,C.re_add,u,P.zero_pair hz,add_zero]

end Pair
end
end ACSP.Cayley.Composition
