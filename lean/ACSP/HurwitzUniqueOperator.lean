import ACSP.HurwitzOperatorPairs

/-! # An intertwiner of the identity fixes every mass

Modulations force the image of the origin mass to be supported at
zero. Normalization fixes its value. Translation gives the result
at every other point.
-/

namespace ACSP.Hurwitz.FiniteModel.Construction
open Module FixedLine
noncomputable section
variable {F k : Type} [Field F] [Fintype F] [Field k]

open Sp Matrix
local notation "J₃" => GroupSp (Fin 3) F
local notation "M₃" => Matrix (Fin 3) (Fin 3) F


local notation "W₃" => Vec (Fin 3) F

local notation "Ops" => Functions F k ≃ₗ[k] Functions F k
variable (ψ : F → kˣ) (add : ∀ a b, ψ (a+b) = ψ a * ψ b) (nt : ∃ a, ψ a ≠ 1)

omit [Fintype F] in
include add in
theorem psi_zero : ψ 0 = 1 :=
  mul_left_cancel (a := ψ 0) (by rw [← add,zero_add,mul_one])

omit [Fintype F] in
theorem shifted (u v : Space F) (f : Functions F k) (x : Space F) :
    shift ψ (Sum.elim u v) f x = (ψ (phaseAt u v x) : k) * f (x-v) := rfl

variable {U : Functions F k ≃ₗ[k] Functions F k} (cov : Covariant ψ 1 U) (norm : Normalized U)

include cov norm add nt
omit [Fintype F] in
theorem fixed_delta : U (delta F k) = delta F k := by
  classical
  funext x
  by_cases hx : x = 0
  · subst x
    exact norm.2 _ (by funext y; simp [reflect,delta])
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  change x i ≠ 0 at hi
  obtain ⟨t,ht⟩ := nt
  let u : Space F := Pi.single i (t / x i)
  have phase : phaseAt u 0 x = t := by
    simp [phaseAt,u,single_dotProduct,hi]
  have fix : shift ψ (Sum.elim u 0) (delta F k) = delta F k := by
    funext y
    rw [shifted]
    by_cases hy : y = 0 <;> simp [delta,hy,phaseAt,psi_zero ψ add]
  have e := cov (Sum.elim u 0) (delta F k)
  rw [act_one,fix] at e
  have eq := congrFun e x
  rw [shifted,phase,sub_zero] at eq
  have z : ((ψ t : k)-1) * U (delta F k) x = 0 := by rw [sub_mul,one_mul,← eq,sub_self]
  rw [(mul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr fun h => ht (Units.ext h))]
  simp [delta,hx]

theorem identity_operator : U = 1 := by
  classical
  have fixed (a : Space F) : U (massAt a) = massAt a := by
    have shift_a : shift ψ (Sum.elim 0 a) (delta F k) = massAt a := by
      funext x
      rw [shifted]
      simp [phaseAt,psi_zero ψ add,delta,sub_eq_zero,massAt]
    have e := cov (Sum.elim 0 a) (delta F k)
    rw [act_one,shift_a,fixed_delta ψ add nt cov norm,shift_a] at e
    exact e
  apply LinearEquiv.ext
  intro f
  have decomp : f = ∑ a : Space F, f a • massAt a := by
    funext x
    simp [Finset.sum_apply,massAt,mul_ite]
  change U f = f
  rw [decomp,map_sum]
  simp only [map_smul,fixed]

omit cov norm in
theorem first_injective : Function.Injective (first ψ) := by
  rw [injective_iff_map_eq_one]
  intro g hg
  have h : Covariant ψ (first ψ g) (second ψ g) := g.property.1
  rw [hg] at h
  exact Subtype.ext (Prod.ext hg (identity_operator ψ add nt h g.property.2))

end
end ACSP.Hurwitz.FiniteModel.Construction
