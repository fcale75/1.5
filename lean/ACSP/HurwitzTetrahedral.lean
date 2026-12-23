import ACSP.HurwitzCuspMap
import Mathlib.Data.Finset.Prod

/-!
# A uniform bound for both pairs of rotations

For i² = r³ of order dividing two and (ir)³ = 1, take four left
cosets of the cyclic subgroup of r, represented by 1,i,j,k. This gives
bounds 24 and 12 according as r has order dividing six or three.
-/
namespace ACSP.Hurwitz.Words
noncomputable section
variable {G D : Type} [Group G] [Group D]
open scoped Classical

structure Tetrahedral (i r : G) : Prop where
  order : i ^ 4 = 1
  central : i ^ 2 = r ^ 3
  triangle : (i*r) ^ 3 = 1

namespace Tetrahedral
variable {i r : G}

def j (i r : G) := r*i*r⁻¹
def k (i r : G) := r*(j i r)*r⁻¹

variable (h : Tetrahedral i r)
include h

theorem rotates : r * k i r * r⁻¹ = i := by
  have a : Commute (r ^ 3) i := h.central ▸ (Commute.refl i).pow_left 2
  rw [k,j,show r * (r * (r*i*r⁻¹) * r⁻¹) * r⁻¹ = r ^ 3 * i * (r ^ 3)⁻¹ by
    simp only [pow_succ,pow_zero,one_mul,mul_inv_rev,mul_assoc],a.mul_inv_cancel]

theorem ij : i * j i r = k i r := by
  have e : i * j i r * k i r * r ^ 3 = 1 := by
    rw [j,k,j,← h.triangle,pow_succ (i*r),sq (i*r),pow_succ r 2,sq r]
    group
  have f : k i r * k i r = r ^ 3 := by
    rw [k,j,show r * (r*i*r⁻¹) * r⁻¹ * (r * (r*i*r⁻¹) * r⁻¹) =
        r * r * (i ^ 2) * r⁻¹ * r⁻¹ by rw [sq]; group,h.central]
    group
  apply mul_right_cancel (b := k i r)
  apply mul_right_cancel (b := r ^ 3)
  rw [e,f,← h.central,← pow_add,h.order]

theorem ik : i * k i r = j i r * r ^ 3 := by
  rw [← h.ij,← mul_assoc,← sq,h.central]
  have a : Commute (r ^ 3) r := (Commute.refl r).pow_left 3
  have b : Commute (r ^ 3) i := h.central ▸ (Commute.refl i).pow_left 2
  exact ((a.mul_right b).mul_right a.inv_right).eq

omit h in
def four (i r : G) : Finset G := {1,i,j i r,k i r}

omit h in
def forms (i r : G) (n : ℕ) : Finset G :=
  ((four i r) ×ˢ (Finset.range n)).image (fun z => z.1 * r ^ z.2)

omit h in
theorem bound (i r : G) (n : ℕ) : (forms i r n).card ≤ 4*n := by
  have a : (four i r).card ≤ 4 := by
    unfold four
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
          (Finset.card_singleton _).le)))))
  unfold forms
  apply Finset.card_image_le.trans
  rw [Finset.card_product,Finset.card_range]
  exact Nat.mul_le_mul_right n a

theorem step (x y : G) (hx : x ∈ ({i,r} : Set G)) (hy : y ∈ four i r) :
    ∃ a ∈ four i r, ∃ m : ℕ, x*y = a*r^m := by
  simp only [four,Finset.mem_insert,Finset.mem_singleton] at hy
  rcases Set.mem_insert_iff.mp hx with rfl | hz
  · rcases hy with rfl | rfl | rfl | rfl
    · exact ⟨x,by simp [four],0,by simp⟩
    · exact ⟨1,by simp [four],3,by rw [← sq,h.central,one_mul]⟩
    · exact ⟨k x r,by simp [four],0,by rw [h.ij,pow_zero,mul_one]⟩
    · exact ⟨j x r,by simp [four],3,h.ik⟩
  have e : x = r := hz
  subst x
  rcases hy with rfl | rfl | rfl | rfl
  · exact ⟨1,by simp [four],1,by simp⟩
  · exact ⟨j y r,by simp [four],1,by rw [j,pow_one,inv_mul_cancel_right]⟩
  · exact ⟨k i r,by simp [four],1,by rw [k,pow_one,inv_mul_cancel_right]⟩
  · exact ⟨i,by simp [four],1,by rw [pow_one,← conjugates_iff,h.rotates]⟩

theorem contains {n : ℕ} (pos : 0 < n) (rn : r ^ n = 1) {g : G}
    (hg : g ∈ Subgroup.closure ({i,r} : Set G)) : g ∈ forms i r n := by
  let S := fun y => ∃ a ∈ four i r, ∃ m : ℕ, y = a*r^m
  have step (x : G) (hx : x ∈ ({i,r} : Set G)) (y : G) (hy : S y) : S (x*y) := by
    obtain ⟨b,hb,l,rfl⟩ := hy
    obtain ⟨a,ha,m,eq⟩ := h.step x b hx hb
    exact ⟨a,ha,m+l,by rw [← mul_assoc,eq,mul_assoc,← pow_add]⟩
  have all : S g := by
    refine Subgroup.closure_induction_left (p := fun z _ => S z)
      ⟨1,by simp [four],0,by simp⟩ (fun x hx y _ => step x hx y) ?_ hg
    intro x hx y _ sy
    have pow (m : ℕ) : S (x^m * y) := by
      induction m with
      | zero => simpa using sy
      | succ m ih => rw [pow_succ',mul_assoc]; exact step x hx _ ih
    have ord : ∃ m : ℕ, x ^ (m+1) = 1 := by
      rcases Set.mem_insert_iff.mp hx with e | e
      · exact ⟨3,e.symm ▸ h.order⟩
      have a : x = r := e
      exact ⟨n-1,by rw [Nat.sub_add_cancel pos,a,rn]⟩
    obtain ⟨m,hm⟩ := ord
    rw [pow_succ,mul_eq_one_iff_eq_inv] at hm
    rw [← hm]
    exact pow m
  obtain ⟨a,ha,m,rfl⟩ := all
  apply Finset.mem_image.mpr
  refine ⟨(a,m%n),Finset.mem_product.mpr ⟨ha,Finset.mem_range.mpr (Nat.mod_lt _ pos)⟩,?_⟩
  change a * r ^ (m%n) = a * r^m
  conv_rhs => rw [← Nat.mod_add_div m n,pow_add,pow_mul,rn,one_pow,mul_one]

end Tetrahedral

end
end ACSP.Hurwitz.Words
