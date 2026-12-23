import ACSP.HurwitzOrderBasis

/-! # The local order and its equality with the standard lattice away from 2 -/
namespace ACSP.Hurwitz.Arithmetic.LocalOrder
open QuaternionAlgebra
open scoped Quaternion
noncomputable section
variable {K : Type} [Field K] [CharZero K] {a b : K}
local notation "D₀" => ℍ[K,a,b]
variable (O : Subring K)

theorem entries_mul (ha : a = -1) (hb : b = -1) {u v : D₀}
    (hu : entries O u) (hv : entries O v) : entries O (u*v) := by
  obtain ⟨x,hx,y,hy,z,hz,w,hw,rfl⟩ := decompose O hu
  obtain ⟨e,he,f,hf,g,hg,l,hl,rfl⟩ := decompose O hv
  have two : (2 : K) ∈ O := ofNat_mem O 2
  rw [vector_mul ha hb]
  apply vector_mem
  all_goals repeat' first | assumption | apply O.add_mem | apply O.sub_mem | apply O.mul_mem

def ringOf (ha : a = -1) (hb : b = -1) : Subring D₀ where
  carrier := {u | entries O u}
  zero_mem' := by simp [entries]
  one_mem' := by simp [entries]
  mul_mem' := entries_mul O ha hb
  add_mem' := by
    intro x y hx hy
    change entries O (x+y)
    simp only [entries,re_add,imI_add,imJ_add,imK_add,add_sub_add_comm,mul_add]
    exact ⟨O.add_mem hx.1 hy.1,O.add_mem hx.2.1 hy.2.1,O.add_mem hx.2.2.1 hy.2.2.1,
      O.add_mem hx.2.2.2 hy.2.2.2⟩
  neg_mem' := by
    intro x hx
    have law (u v : K) : -u - -v = -(u-v) := by ring
    change entries O (-x)
    simp only [entries,re_neg,imI_neg,imJ_neg,imK_neg,law,mul_neg]
    exact ⟨O.neg_mem hx.1,O.neg_mem hx.2.1,O.neg_mem hx.2.2.1,O.neg_mem hx.2.2.2⟩

omit [CharZero K] in
theorem away (half : (2 : K)⁻¹ ∈ O) (u : D₀) [NeZero (2 : K)] :
    entries O u ↔ u.re ∈ O ∧ u.imI ∈ O ∧ u.imJ ∈ O ∧ u.imK ∈ O := by
  constructor
  · rintro ⟨x,y,z,w⟩
    have t := O.mul_mem half w
    rw [inv_mul_cancel_left₀ (NeZero.ne 2)] at t
    exact ⟨by simpa using O.add_mem x t,by simpa using O.add_mem y t,
      by simpa using O.add_mem z t,t⟩
  rintro ⟨x,y,z,w⟩
  exact ⟨O.sub_mem x w,O.sub_mem y w,O.sub_mem z w,O.mul_mem (ofNat_mem O 2) w⟩

end
end ACSP.Hurwitz.Arithmetic.LocalOrder
