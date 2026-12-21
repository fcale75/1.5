import ACSP.ResidualConductor
import Mathlib.RepresentationTheory.Character

/-! # Comparing odd-order matrices over the 2-adic field and its residue field -/
namespace ACSP.Hecke.Wild
open Matrix OddDivision
noncomputable section
local notation "K" => PadicAlgCl 2
local notation "O" => order (PadicAlgCl 2)
variable {k : Type} [Field k] {π : order (PadicAlgCl 2) →+* k}

/-- Only the coefficients of the polynomial need integral lifts. -/
def Reduces (π : order (PadicAlgCl 2) →+* k) (x : K) (a : k) : Prop :=
  ∃ y : O, y.val = x ∧ π y = a

def ReducesPolynomial (π : order (PadicAlgCl 2) →+* k)
    (A : GL (Fin 2) K) (B : GL (Fin 2) k) : Prop :=
  Reduces π A.val.trace B.val.trace ∧ Reduces π A.val.det B.val.det

theorem Reduces.unique {x : K} {a b : k} (h : Reduces π x a) (h' : Reduces π x b) :
    a = b := by
  obtain ⟨y,e,rfl⟩ := h
  obtain ⟨z,f,rfl⟩ := h'
  exact congrArg π (Subtype.ext (e.trans f.symm))

theorem Reduces.cast (π : order (PadicAlgCl 2) →+* k) (n : ℕ) :
    Reduces π (n:K) (n:k) :=
  ⟨n,by simp,by simp⟩

theorem Reduces.near {x y : K} {a : k} (h : Reduces π x a) (h' : Reduces π y a) :
    ‖x-y‖ < 1 := by
  obtain ⟨u,rfl,hu⟩ := h
  obtain ⟨v,rfl,hv⟩ := h'
  let z := u-v
  have hz : π z = 0 := by rw [show z = u-v from rfl,map_sub,hu,hv,sub_self]
  change ‖z.val‖ < 1
  by_contra! le
  let w : O := ⟨z.val⁻¹,by change ‖z.val⁻¹‖ ≤ 1; rw [norm_inv]; exact inv_le_one_of_one_le₀ le⟩
  have nz : z.val ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le le)
  have eq : z*w = 1 := Subtype.ext (mul_inv_cancel₀ nz)
  exact one_ne_zero (α := k) (by rw [← map_one π,← eq,map_mul,hz,zero_mul])

theorem ReducesPolynomial.lift_identity {A : GL (Fin 2) K} {B : GL (Fin 2) k}
    (h : ReducesPolynomial π A B) {m : ℕ} (odd : Odd m) (pow : A^m = 1)
    (kill : B = 1) : A = 1 := by
  subst B
  obtain ⟨t,d⟩ := h
  rw [Units.val_one,trace_one,Fintype.card_fin] at t
  rw [Units.val_one,det_one] at d
  exact odd_residual_identity A odd pow (t.near (Reduces.cast π 2))
    (d.near (by simpa using Reduces.cast π 1))

variable [CharP k 2]

theorem ReducesPolynomial.reduce_identity {A : GL (Fin 2) K} {B : GL (Fin 2) k}
    (h : ReducesPolynomial π A B) {m : ℕ} (odd : Odd m) (pow : B^m = 1)
    (kill : A = 1) : B = 1 := by
  subst A
  obtain ⟨t,d⟩ := h
  rw [Units.val_one,trace_one,Fintype.card_fin] at t
  rw [Units.val_one,det_one] at d
  have tr : B.val.trace = 0 := by simpa [CharTwo.two_eq_zero] using t.unique (Reduces.cast π 2)
  have det : B.val.det = 1 := d.unique (by simpa using Reduces.cast π 1)
  have ch := B.val.aeval_self_charpoly
  rw [charpoly_fin_two,tr,det] at ch
  simp only [map_add,_root_.map_pow,Polynomial.aeval_X,
    map_one,map_zero,zero_mul,sub_zero] at ch
  have sq : B^2 = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val,Units.val_one]
    exact (eq_neg_of_add_eq_zero_left ch).trans (by simp [CharTwo.neg_eq])
  obtain ⟨j,rfl⟩ := odd
  rwa [pow_succ,pow_mul,sq,one_pow,one_mul] at pow

end
end ACSP.Hecke.Wild
