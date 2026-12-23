import ACSP.HurwitzMomentumSum

/-! # The finite Weil matrix on a point mass

Apply the momentum sum to the inverse image of the mass at
zero. Its value at zero is one because it is even. After applying
the Weil operator, covariance turns every summand into a single
point mass at the transformed position.
-/

namespace ACSP.Hurwitz.FiniteModel
open Module FixedLine
noncomputable section
variable {F k : Type} [Field F] [Fintype F] [Field k]

open Sp Matrix
local notation "J₃" => GroupSp (Fin 3) F
local notation "M₃" => Matrix (Fin 3) (Fin 3) F


local notation "W₃" => Vec (Fin 3) F
variable (D : Formulas F k)
variable [CharP k 2] [DecidableEq F] (odd : Odd (Fintype.card F)) (two : (2 : F) ≠ 0)

omit [CharP k 2] in
include two in
theorem translate_origin (u v : Space F) :
    translateBy D (Sum.elim u v) (delta F k) = (D.ψ ((u ⬝ᵥ v)/2) : k) • massAt v := by
  funext x
  rw [translate_pair,Pi.smul_apply,smul_eq_mul]
  by_cases h : x = v
  · have phase : phaseAt u v v = (u ⬝ᵥ v)/2 := by
      rw [phaseAt]
      field_simp
      ring
    simp [h,phase,delta_zero,massAt]
  simp [delta,massAt,sub_eq_zero,h]

def outputPair (g : J₃) (a b : Space F) : Space F × Space F :=
  let w := act g (Sum.elim b a)
  (w ∘ Sum.inr,w ∘ Sum.inl)

omit [CharP k 2] in
include two in
theorem transformed_mass (g : J₃) (a b : Space F) :
    (D.ψ (-(b ⬝ᵥ a)/2) : k) • translateBy D (act g (Sum.elim b a)) (delta F k) =
      let (c,e) := outputPair g a b
      (D.ψ (((e ⬝ᵥ c) - (b ⬝ᵥ a))/2) : k) • massAt c := by
  let p := outputPair g a b
  have eq : act g (Sum.elim b a) = Sum.elim p.2 p.1 := by ext (i|i) <;> rfl
  rw [eq,translate_origin D two,← mul_smul,← Units.val_mul,← D.add]
  have arg : -(b ⬝ᵥ a)/2 + (p.2 ⬝ᵥ p.1)/2 = ((p.2 ⬝ᵥ p.1)-(b ⬝ᵥ a))/2 := by ring
  rw [arg]

include odd two in
theorem point_mass_formula (g : J₃) (a : Space F) :
    D.Ω g (massAt a) = ∑ b : Space F,
      let (c,e) := outputPair g a b
      (D.ψ (((e ⬝ᵥ c) - (b ⬝ᵥ a))/2) : k) • massAt c := by
  let f := D.Ω g⁻¹ (delta F k)
  have unit : f 0 = 1 := (D.origin odd two g⁻¹ _ delta_even).trans delta_zero
  have cancel : D.Ω g f = delta F k := by
    unfold f
    rw [← LinearEquiv.mul_apply,← map_mul,mul_inv_cancel,map_one]
    rfl
  rw [← sum_momenta D odd two a f unit,map_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [map_smul,finite_covariance D two g _ _,cancel]
  exact transformed_mass D two g a b

end
end ACSP.Hurwitz.FiniteModel
