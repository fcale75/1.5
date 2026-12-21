import ACSP.MilnorSymbols
import ACSP.KubotaRestriction

/-! # Evaluation of Milnor symbols at finite and real places -/
namespace ACSP.Milnor
noncomputable section
variable {K L : Type} [Field K] [Field L]
open Kubota Hecke QuadraticForms Kernel

theorem inverse_symbol (a b : Kˣ) : symbol a⁻¹ b = -symbol a b := by
  have h := symbol_left (1:Kˣ) 1 b
  rw [one_mul] at h
  have z : symbol 1 b = 0 := add_left_cancel (h.symm.trans (add_zero _).symm)
  exact eq_neg_of_add_eq_zero_left (by rw [← symbol_left,inv_mul_cancel,z])

theorem symbol_sum (z : KTwo K) :
    ∃ (n : ℕ) (a b : Fin n → Kˣ), z = ∑ i, symbol (a i) (b i) := by
  apply induction _ z
  · exact ⟨0,1,1,by simp⟩
  · exact fun a b => ⟨1,fun _ => a,fun _ => b,by simp⟩
  · rintro _ ⟨n,a,b,rfl⟩
    exact ⟨n,fun i => (a i)⁻¹,b,by simp only [inverse_symbol,Finset.sum_neg_distrib]⟩
  rintro _ _ ⟨n,a,b,rfl⟩ ⟨m,c,d,rfl⟩
  refine ⟨n+m,Fin.append a c,Fin.append b d,?_⟩
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right]

def hilbert (K : Type) [Field K] [CharZero K] [Bilinear K] : KTwo K →+ Kernel.Circle :=
  descend (fun a b => angle (pair a b))
    (fun a b c => by rw [pair_mul,angle_mul])
    (fun a b c => by rw [Bilinear.right,angle_mul])
    (fun a b h => by rw [pair_sum h,angle_one])

theorem hilbert_symbol [CharZero K] [Bilinear K] (a b : Kˣ) :
    hilbert K (symbol a b) = angle (pair a b) :=
  descend_symbol (fun x y => angle (pair x y)) _ _ _ a b

theorem sign_sum {I : Type} [Fintype I] (p : I → C2) :
    (∑ i, angle (p i)) = angle (∏ i, p i) := by
  classical
  suffices e : ∀ s : Finset I, (∑ i ∈ s, angle (p i)) = angle (∏ i ∈ s, p i) from e _
  intro s
  induction s using Finset.induction_on with
  | empty => simp [angle_one]
  | insert x s h ih => rw [Finset.sum_insert h,Finset.prod_insert h,angle_mul,ih]

theorem hilbert_two [CharZero K] [Bilinear K] (z : KTwo K) :
    hilbert K z + hilbert K z = 0 := by
  obtain ⟨n,a,b,rfl⟩ := symbol_sum z
  simp only [map_sum,hilbert_symbol]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun i _ => by rw [← angle_mul,cancel_sign,angle_one]

def realSign (σ : K →+* ℝ) : KTwo K →+ Kernel.Circle :=
  let p := fun a b => angle (realHilbert σ a b)
  have sym (a b : Kˣ) : p a b = p b a := by
    simp only [p,realHilbert_value,and_comm]
  have mul (a b c : Kˣ) : p a (b*c) = p a b + p a c := by
    unfold p realHilbert
    split
    · simp [angle_one]
    rw [map_mul,angle_mul]
  descend p (fun a b c => by rw [sym,mul,sym c a,sym c b]) mul
    (fun a b h => by
      have e : σ a.val + σ b.val = 1 := by rw [← map_add,h,map_one]
      have ne : ¬ (σ a.val < 0 ∧ σ b.val < 0) := by rintro ⟨u,v⟩; linarith
      unfold p
      rw [realHilbert_value,ite_eq_right ne,angle_one])

theorem realSign_symbol (σ : K →+* ℝ) (a b : Kˣ) :
    realSign σ (symbol a b) = angle (realHilbert σ a b) :=
  by unfold realSign; exact descend_symbol (fun x y => angle (realHilbert σ x y)) _ _ _ a b

end
end ACSP.Milnor
