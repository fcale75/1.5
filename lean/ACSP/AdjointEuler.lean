import ACSP.TracelessLine

/-! # The adjoint Euler factor from the action of inertia

An inertia invariant in the adjoint representation is a traceless
matrix commuting with inertia. Geometric Frobenius acts on this space
by inverse conjugation by arithmetic Frobenius.
-/
namespace ACSP.Adjoint
open Matrix
noncomputable section
variable {k : Type} [Field k] [CharZero k]
local notation "M" => Matrix (Fin 2) (Fin 2) k
local notation "L" => GL (Fin 2) k
variable {G : Type} [Group G] (I : Subgroup G) (τ : G →* GL (Fin 2) k)

def fixed : Submodule k (M) where
  carrier := {X | X.trace = 0 ∧ ∀ g ∈ I, X*(τ g).val = (τ g).val*X}
  zero_mem' := by simp
  add_mem' := by
    rintro X Y ⟨x,h⟩ ⟨y,l⟩
    exact ⟨by rw [trace_add,x,y,add_zero],fun g hg => by rw [add_mul,mul_add,h g hg,l g hg]⟩
  smul_mem' := by
    rintro a X ⟨x,h⟩
    exact ⟨by rw [trace_smul,x,smul_zero],fun g hg => by
      rw [Matrix.smul_mul,Matrix.mul_smul,h g hg]⟩

variable [normal : I.Normal] (f : G)

def geometric : Module.End k (fixed I τ) where
  toFun X := ⟨((τ f)⁻¹).val * X.val * (τ f).val,by
    constructor
    · rw [trace_mul_cycle,Units.mul_inv,one_mul]
      exact X.property.1
    intro g hg
    have m := X.property.2 _ (Subgroup.Normal.conj_mem (inferInstance : I.Normal) g hg f)
    rw [map_mul,map_mul,map_inv,Units.val_mul,Units.val_mul] at m
    have h := congrArg (fun Y => ((τ f)⁻¹).val * Y * (τ f).val) m
    simp only [mul_assoc,Units.inv_mul_cancel_left,Units.inv_mul,mul_one] at h ⊢
    exact h⟩
  map_add' X Y := Subtype.ext (by simp only [Submodule.coe_add,mul_add,add_mul])
  map_smul' a X := Subtype.ext (by simp only [RingHom.id_apply,Submodule.coe_smul_of_tower,
    Matrix.mul_smul,Matrix.smul_mul])

def euler (z : k) : k := LinearMap.det (LinearMap.id - z • geometric I τ f)

omit [CharZero k] in
include normal in
theorem no_fixed (nonzero : euler I τ f 1 ≠ 0) (X : M) (hx : X ∈ fixed I τ)
    (comm : X * (τ f).val = (τ f).val * X) : X = 0 := by
  let x : fixed I τ := ⟨X,hx⟩
  have h : geometric I τ f x = x := by
    apply Subtype.ext
    change ((τ f)⁻¹).val * X * (τ f).val = X
    rw [mul_assoc,comm,← mul_assoc,Units.inv_mul,one_mul]
  by_contra ne
  apply nonzero
  apply LinearMap.det_eq_zero_iff_ker_ne_bot.mpr
  apply (Submodule.ne_bot_iff _).mpr
  refine ⟨x,LinearMap.mem_ker.mpr ?_,fun he => ne (congrArg Subtype.val he)⟩
  rw [one_smul,LinearMap.sub_apply,LinearMap.id_apply,h,sub_self]

theorem nonscalar (nonzero : euler I τ f 1 ≠ 0) :
    ∃ g ∈ I, part (τ g).val ≠ 0 := by
  by_contra! h
  have scalar (X : M) (e : part X = 0) (Y : M) : Y*X = X*Y := by
    have m := sub_eq_zero.mp e
    conv_lhs => rhs; rw [m]
    conv_rhs => lhs; rw [m]
    rw [Matrix.mul_smul,mul_one,Matrix.smul_mul,one_mul]
  have all (X : M) (e : X.trace = 0) : X ∈ fixed I τ :=
    ⟨e,fun g hg => scalar _ (h g hg) X⟩
  have ef := no_fixed I τ f nonzero _ (all _ (trace_part _)) (part_comm (X := (τ f).val) rfl)
  let X : M := !![0,1;0,0]
  have eq := no_fixed I τ f nonzero X (all X (by simp [X,trace_fin_two])) (scalar _ ef X)
  exact one_ne_zero (congrArg (fun A : M => A 0 1) eq)

end
end ACSP.Adjoint
