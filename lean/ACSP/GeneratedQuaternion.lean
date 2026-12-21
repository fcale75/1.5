import ACSP.PairQuaternion
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The quaternion subalgebra determined by two entries of a point

Subtract the scalar parts and then subtract the projection of the
second vector onto the first. The resulting pair gives an explicit
embedding with image the span of 1, x, y, xy.
-/
namespace ACSP.Cayley.Composition
open QuaternionAlgebra
open scoped Quaternion
noncomputable section

variable {F O : Type} [Field F] [NonAssocRing O] [Module F O] [StarRing O]
    [IsScalarTower F O O] [SMulCommClass F O O]
    (C : Composition F O) (x y : O)

def coefficient := (C.norm (C.pure x) + C.norm (C.pure y) - C.norm (C.pure x + C.pure y)) /
    (2 * C.norm (C.pure x))

def second := C.pure y + C.coefficient x y • C.pure x

variable [CharZero F] (hx : C.norm (C.pure x) ≠ 0)

def generators (hx : C.norm (C.pure x) ≠ 0) : C.Pair :=
  let h := C.orthogonal (C.pure_star x) (C.pure_star y) (c := C.coefficient x y) (by
    rw [coefficient,mul_comm 2,mul_assoc,div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hx)])
  ⟨C.pure x,C.second x y,C.pure_star x,h.1,h.2⟩

namespace Pair
variable {C} (P : C.Pair)
omit [IsScalarTower F O O] [SMulCommClass F O O] [CharZero F] in
theorem i_mem : P.i ∈ LinearMap.range P.map := by
  exact ⟨⟨0,1,0,0⟩,by simp [map]⟩

omit [IsScalarTower F O O] [SMulCommClass F O O] [CharZero F] in
theorem j_mem : P.j ∈ LinearMap.range P.map := by
  exact ⟨⟨0,0,1,0⟩,by simp [map]⟩

omit [IsScalarTower F O O] [SMulCommClass F O O] [CharZero F] in
theorem scalar_mem (a : F) : a • (1 : O) ∈ LinearMap.range P.map := ⟨_,P.scalar a⟩

omit [CharZero F] in
theorem mul_mem {x y : O} (hx : x ∈ LinearMap.range P.map) (hy : y ∈ LinearMap.range P.map) :
    x * y ∈ LinearMap.range P.map := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨_,P.product a b⟩

end Pair

theorem first_mem : x ∈ LinearMap.range (C.generators x y hx).map := by
  let P := C.generators x y hx
  have h : C.pure x ∈ LinearMap.range P.map := P.i_mem
  simpa only [pure,sub_add_cancel] using (LinearMap.range P.map).add_mem h (P.scalar_mem (C.re x))

theorem second_mem : y ∈ LinearMap.range (C.generators x y hx).map := by
  let P := C.generators x y hx
  let S := LinearMap.range P.map
  have h : C.pure y + C.coefficient x y • P.i ∈ S := P.j_mem
  have u : C.pure y ∈ S := by
    simpa only [add_sub_cancel_right] using S.sub_mem h (S.smul_mem (C.coefficient x y) P.i_mem)
  simpa only [pure,sub_add_cancel] using S.add_mem u (P.scalar_mem (C.re y))

theorem range_le {S : Submodule F O} (one : (1 : O) ∈ S) (memx : x ∈ S)
    (memy : y ∈ S) (xy : x * y ∈ S) : LinearMap.range (C.generators x y hx).map ≤ S := by
  let P := C.generators x y hx
  have i : C.pure x ∈ S := S.sub_mem memx (S.smul_mem _ one)
  have j : C.pure y ∈ S := S.sub_mem memy (S.smul_mem _ one)
  have u : C.pure x * C.pure y ∈ S := by
    rw [pure,pure,sub_mul,mul_sub,mul_smul_comm,mul_one,smul_mul_assoc,one_mul]
    exact S.sub_mem (S.sub_mem xy (S.smul_mem _ memx)) (S.smul_mem _ j)
  have v : P.k ∈ S := by
    change C.pure x * (C.pure y + C.coefficient x y • C.pure x) ∈ S
    rw [mul_add,mul_smul_comm,C.square (C.pure_star x)]
    exact S.add_mem u (S.smul_mem _ (S.smul_mem _ one))
  rintro _ ⟨a,rfl⟩
  have j' : P.j ∈ S := S.add_mem j (S.smul_mem _ i)
  exact S.add_mem (S.add_mem (S.add_mem (S.smul_mem a.re one)
    (S.smul_mem a.imI i)) (S.smul_mem a.imJ j')) (S.smul_mem a.imK v)

theorem range_eq : LinearMap.range (C.generators x y hx).map =
    Submodule.span F ({1,x,y,x*y} : Set O) := by
  apply le_antisymm
  · apply C.range_le x y hx <;> apply Submodule.subset_span <;> simp
  refine Submodule.span_le.mpr ?_
  let P := C.generators x y hx
  have a := C.first_mem x y hx
  have b := C.second_mem x y hx
  intro z hz
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ⟨_,P.unital⟩
  · exact a
  · exact b
  · exact P.mul_mem a b

theorem point [Nontrivial O] {h : Fin 3 → Fˣ} {p : Matrix (Fin 3) (Fin 3) O}
    {d : Fin 3 → F} (herm : SelfAdjoint h p) (idp : p * p = p)
    (diag : ∀ i, p i i = d i • (1 : O)) (tr : d 0 + d 1 + d 2 = 1) (ne : d 0 ≠ 0)
    (fst : C.norm (C.pure (p 1 0)) ≠ 0) (snd : C.norm (C.second (p 1 0) (p 0 2)) ≠ 0) :
    let P := C.generators (p 1 0) (p 0 2) fst
    Function.Injective P.map ∧ ∀ i j, p i j ∈ LinearMap.range P.map := by
  intro P
  have a := C.first_mem (p 1 0) (p 0 2) fst
  have b := C.second_mem (p 1 0) (p 0 2) fst
  refine ⟨P.injective (neg_ne_zero.mpr fst) (neg_ne_zero.mpr snd),
    entries herm idp diag tr ne ⟨_,P.unital⟩ ?_ a b (P.mul_mem a b)⟩
  rintro _ ⟨z,rfl⟩
  exact ⟨_,P.conjugation z⟩

end
end ACSP.Cayley.Composition
