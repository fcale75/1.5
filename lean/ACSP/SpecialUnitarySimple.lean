import ACSP.UnitaryAdjoint

/-! # Simplicity after restriction of scalars

If I is only an additive ideal of the special unitary Lie algebra,
I + w I is stable under all matrix commutators. No linearity of I
over the fixed field of the involution is needed.
-/
namespace ACSP.Picard.Sim.Infinitesimal
open Matrix Shear
open scoped Matrix
noncomputable section
variable {K : Type} [Field K] [CharZero K]
local notation "M" => Matrix (Fin 3) (Fin 3) K
variable [StarRing K] (H : GL (Fin 3) K) (h : H.valᴴ = H.val)
    (w : K) (hw : star w = -w) (nz : w ≠ 0)

variable (S : AddSubgroup (Matrix (Fin 3) (Fin 3) K))
    (sub : ∀ A ∈ S, special H A)
    (closed : ∀ X, special H X → ∀ A ∈ S, X * A - A * X ∈ S)

def doubled : AddSubgroup (M) where
  carrier := {X | ∃ A ∈ S, ∃ B ∈ S, X = A + w • B}
  zero_mem' := ⟨0,S.zero_mem,0,S.zero_mem,by simp⟩
  add_mem' := by
    rintro _ _ ⟨A,a,B,b,rfl⟩ ⟨C,c,D,d,rfl⟩
    exact ⟨_,S.add_mem a c,_,S.add_mem b d,by rw [smul_add,add_add_add_comm]⟩
  neg_mem' := by
    rintro _ ⟨A,a,B,b,rfl⟩
    exact ⟨_,S.neg_mem a,_,S.neg_mem b,by rw [smul_neg,neg_add]⟩

include h hw nz closed in
theorem commutator_mem (X : M) {A : M} (a : A ∈ S) :
    X * A - A * X ∈ doubled w S := by
  let t := X.trace / 3
  have tr : (X - t • (1:M)).trace = 0 := by
    rw [trace_sub,trace_smul,trace_one,Fintype.card_fin,Nat.cast_ofNat,smul_eq_mul]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ (by norm_num : (3:K) ≠ 0)).symm
  obtain ⟨Y,Z,y,z,e⟩ := split_special H h w hw nz _ tr
  refine ⟨_,closed _ y _ a,_,closed _ z _ a,?_⟩
  conv_lhs => rw [← sub_add_cancel X (t • (1:M)),e]
  simp only [add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,smul_sub]
  abel

include h hw nz closed in
theorem doubled_stable : Stable (doubled w S) := by
  rintro X _ ⟨A,a,B,b,rfl⟩
  have e := (doubled w S).add_mem (commutator_mem H h w hw nz S closed X a)
    (commutator_mem H h w hw nz S closed (w • X) b)
  rw [mul_add,add_mul,Matrix.mul_smul,Matrix.smul_mul,add_sub_add_comm]
  rwa [Matrix.smul_mul,Matrix.mul_smul] at e

include hw sub in
theorem descend {X : M} (hx : special H X) (m : X ∈ doubled w S) : X ∈ S := by
  obtain ⟨A,a,B,b,rfl⟩ := m
  have eq := hx.2
  rw [adj_add,adj_smul,hw,(sub A a).2,(sub B b).2,neg_smul,smul_neg,
    neg_neg,neg_add] at eq
  have z : (2:K) • (w • B) = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.mpr (add_left_cancel eq)
  rw [(smul_eq_zero.mp z).resolve_left two_ne_zero,add_zero]
  exact a

/-- Every nonzero additive ideal contains all trace-zero skew-adjoint matrices. -/
def SimpleSpecial : Prop :=
  ∀ I : AddSubgroup (M), (∀ A ∈ I, special H A) →
    (∀ X, special H X → ∀ A ∈ I, X * A - A * X ∈ I) →
    (∃ A ∈ I, A ≠ 0) → ∀ X, special H X → X ∈ I

include h hw nz in
theorem simple_special : SimpleSpecial H := by
  rintro I le st ⟨A,a,ne⟩ X hx
  apply descend H w hw I le hx
  have mem : A ∈ doubled w I := ⟨A,a,0,I.zero_mem,by simp⟩
  exact trace_free_ideal (doubled_stable H h w hw nz I st) mem (le A a).1 ne X hx.1

end
end ACSP.Picard.Sim.Infinitesimal
