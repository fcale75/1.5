import ACSP.DihedralAuxiliaryOrder

/-! # Norm, dual isogeny and the bundle identity for the chosen order -/
namespace ACSP.Hermitian.Orders
open Module Submodule
noncomputable section
variable {D : Type} [DivisionRing D] [StarRing D]

open Form.UnitPair.Frame NumberField IsDedekindDomain
variable {r : ℕ}
namespace AuxiliaryOrder
variable (A : AuxiliaryOrder D r)

def b := beta A.u

theorem norm : star A.b * A.b = (A.p : A.S) := by
  apply (inclusion A.S).inj
  rw [map_mul,(inclusion A.S).conj,map_natCast]
  have h : (inclusion A.S).inc A.b = beta (A.u : D) := by
    rw [b,beta,map_add,map_add,map_one]
    rfl
  rw [h]
  exact beta_norm _ A.pure A.square A.eq

theorem norm_right : A.b * star A.b = (A.p : A.S) := by
  have e : star A.u = -A.u := Subtype.ext A.pure
  rw [← A.norm,b,beta,star_add,star_add,star_one,e]
  simp only [mul_add,add_mul,mul_neg,neg_mul,one_mul,mul_one]
  abel

theorem adjoint_product {I : Type} [Fintype I] [DecidableEq I] :
    Matrix.scalar I (star A.b) * Matrix.scalar I A.b =
      A.p • (1 : Matrix I I A.S) ∧
    Matrix.scalar I A.b * Matrix.scalar I (star A.b) = A.p • (1 : Matrix I I A.S) := by
  rw [← map_mul,← map_mul,A.norm,A.norm_right,map_natCast,nsmul_eq_mul,mul_one]
  exact ⟨rfl,rfl⟩

variable {C : Type} [AddCommGroup C] {m : ℕ}
    {B : PicardAction (inclusion A.S) (Fin 3 ⊕ Fin m) C} (R : EllipticRows B)

theorem pull_power [CharZero D] :
    B.pull (Matrix.scalar _ A.b) R.bundle = A.p • R.bundle :=
  R.isogeny A.u A.pure A.square A.eq

end AuxiliaryOrder
end
end ACSP.Hermitian.Orders
