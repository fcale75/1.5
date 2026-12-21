import ACSP.OddCancellation

/-!
# Rational endomorphisms integral above two

The units are those rational automorphisms for which both directions
have an odd denominator. At every odd prime we use only the Tate
module condition and cancellation by that prime.
-/
namespace ACSP.Inversion.Integrality
noncomputable section
variable {A Γ : Type} [Ring A] [Group Γ] (O : Subring A)

def aboveTwo : Subring A where
  carrier := {x | OddIntegral O.toAddSubgroup x}
  one_mem' := ⟨1,odd_one,by simp⟩
  zero_mem' := ⟨1,odd_one,by simp⟩
  neg_mem' := by
    rintro x ⟨n,hn,h⟩
    exact ⟨n,hn,by rw [smul_neg]; exact O.neg_mem h⟩
  add_mem' := by
    rintro x y ⟨m,hm,h⟩ ⟨n,hn,k⟩
    refine ⟨m*n,hm.mul hn,?_⟩
    rw [smul_add,mul_smul,mul_smul,smul_comm m n x]
    exact O.add_mem (O.toAddSubgroup.nsmul_mem h _) (O.toAddSubgroup.nsmul_mem k _)
  mul_mem' := by
    rintro x y ⟨m,hm,h⟩ ⟨n,hn,k⟩
    refine ⟨m*n,hm.mul hn,?_⟩
    rw [mul_smul,← mul_smul_comm,← smul_mul_assoc]
    exact O.mul_mem h k

theorem subring_le : O ≤ aboveTwo O := fun x h => ⟨1,odd_one,by simpa using h⟩

def domain (ρ : Γ →* A) : Subgroup Γ where
  carrier := {x | ρ x ∈ aboveTwo O ∧ ρ x⁻¹ ∈ aboveTwo O}
  one_mem' := by simp
  inv_mem' := fun x => by
    change ρ _ ∈ aboveTwo O ∧ ρ _ ∈ aboveTwo O
    rw [inv_inv]
    exact ⟨x.2,x.1⟩
  mul_mem' := by
    rintro x y ⟨h,h'⟩ ⟨k,k'⟩
    change ρ (x*y) ∈ aboveTwo O ∧ ρ (x*y)⁻¹ ∈ aboveTwo O
    rw [map_mul,mul_inv_rev,map_mul]
    exact ⟨(aboveTwo O).mul_mem h k,(aboveTwo O).mul_mem k' h'⟩

structure OddTests (O : Subring A) where
  localAt : ℕ → AddSubgroup A
  one : ∀ p, 1 ∈ localAt p
  cancel : ∀ p : ℕ, p.Prime → Odd p → Cancels O.toAddSubgroup (localAt p) p

namespace OddTests
variable {O} (T : OddTests O)

theorem endomorphism {x : A} (h : x ∈ aboveTwo O)
    (good : ∀ p : ℕ, p.Prime → Odd p → x ∈ T.localAt p) : x ∈ O :=
  OddIntegral.integral T.localAt T.cancel h good

theorem congruence {x : A} {c : ℕ}
    (h : ∃ u ∈ aboveTwo O, (2^c : ℕ) • u = x - 1)
    (good : ∀ p : ℕ, p.Prime → Odd p → x ∈ T.localAt p) :
    ∃ u ∈ O, (2^c : ℕ) • u = x - 1 := by
  obtain ⟨u,h,e⟩ := h
  refine ⟨u,OddIntegral.divisible T.localAt T.cancel h c ?_,e⟩
  intro p hp odd
  rw [e]
  exact (T.localAt p).sub_mem (good p hp odd) (T.one p)

end OddTests
end
end ACSP.Inversion.Integrality
