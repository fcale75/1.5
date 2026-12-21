import ACSP.OrderAboveTwo
import Mathlib.RingTheory.Coprime.Lemmas

/-! # The denominator of a rational endomorphism at a prime -/
namespace ACSP.Inversion.Integrality
noncomputable section
variable {W : Type} [AddCommGroup W] (H : AddSubgroup W)

def atPrime (p : ℕ) : AddSubgroup W where
  carrier := {x | ∃ n : ℕ, p.Coprime n ∧ n • x ∈ H}
  zero_mem' := ⟨1,Nat.coprime_one_right _,by simp⟩
  add_mem' := by
    rintro x y ⟨n,hn,hx⟩ ⟨m,hm,hy⟩
    refine ⟨n*m,hn.mul_right hm,?_⟩
    rw [smul_add,mul_smul,mul_smul,smul_comm n m x]
    exact H.add_mem (H.nsmul_mem hx m) (H.nsmul_mem hy n)
  neg_mem' := by
    rintro x ⟨n,hn,hx⟩
    exact ⟨n,hn,by rw [smul_neg]; exact H.neg_mem hx⟩

theorem cancels_atPrime (p : ℕ) : Cancels H (atPrime H p) p := by
  rintro x ⟨n,hn,hx⟩ hp
  obtain ⟨a,b,e⟩ := Nat.isCoprime_iff_coprime.mpr hn
  have m : (a*(p:ℤ) + b*(n:ℤ)) • x ∈ H := by
    rw [add_smul,mul_smul,mul_smul,natCast_zsmul,natCast_zsmul]
    exact H.add_mem (H.zsmul_mem hp _) (H.zsmul_mem hx _)
  rwa [e,one_smul] at m

theorem test_denominator {p : ℕ} (hp : p.Prime) (x : W)
    (den : ∃ n : ℕ, n ≠ 0 ∧ n • x ∈ H)
    (divide : ∀ m : ℕ, (p*m) • x ∈ H → m • x ∈ H) :
    x ∈ atPrime H p := by
  classical
  obtain ⟨nz,h⟩ := Nat.find_spec den
  refine ⟨Nat.find den,hp.coprime_iff_not_dvd.mpr ?_,h⟩
  rintro ⟨m,hm⟩
  rw [hm] at nz h
  have pos := Nat.pos_of_ne_zero (mul_ne_zero_iff.mp nz).2
  have le := Nat.find_min' den (m := m) ⟨pos.ne',divide m h⟩
  rw [hm] at le
  exact (lt_mul_of_one_lt_left pos hp.one_lt).not_ge le

def primeTests {A : Type} [Ring A] (O : Subring A) : OddTests O where
  localAt := atPrime O.toAddSubgroup
  one p := ⟨1,Nat.coprime_one_right p,by rw [one_smul]; exact O.one_mem⟩
  cancel p _ _ := cancels_atPrime O.toAddSubgroup p

end
end ACSP.Inversion.Integrality

