import ACSP.HurwitzTwoCosets

/-! # The order of the subgroup used for restriction -/
namespace ACSP.Hurwitz.FiniteModel.Blocks
open Matrix Sp
noncomputable section
variable {F k : Type} [Field F] [Field k]
local notation "L" => SpecialLinearGroup (Fin 2) F
local notation "J₃" => GroupSp (Fin 3) F
local notation "M₃" => Matrix (Fin 3) (Fin 3) F
local notation "M₆" => Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) F
local notation "Triple" => L × L × L
open ProductCohomology Inflation
open scoped Matrix

variable [Fintype F]

def cosets : Triple ⊕ Triple → enlarged (F := F)
  | .inl x => ⟨inclusion x,x,Or.inl rfl⟩
  | .inr x => ⟨mix (w F) * inclusion x,x,Or.inr rfl⟩

theorem cosets_bijective : Function.Bijective (cosets (F := F)) := by
  constructor
  · rintro (x|x) (y|y) e
    · exact congrArg Sum.inl (inclusion_injective (congrArg Subtype.val e))
    · exact (separate x y (congrArg Subtype.val e)).elim
    · exact (separate y x (congrArg Subtype.val e.symm)).elim
    · have eq : mix (w F) * inclusion x = mix (w F) * inclusion y := congrArg Subtype.val e
      exact congrArg Sum.inr (inclusion_injective (mul_left_cancel eq))
  intro g
  obtain ⟨x,h|h⟩ := cover g
  · exact ⟨.inl x,Subtype.ext h.symm⟩
  · exact ⟨.inr x,Subtype.ext h.symm⟩

theorem enlarged_card :
    Nat.card (enlarged (F := F)) = 2 * (Nat.card L)^3 := by
  rw [← Nat.card_congr (Equiv.ofBijective _ (cosets_bijective (F := F))),
    Nat.card_sum,Nat.card_prod,Nat.card_prod]
  ring

theorem index_equation :
    (enlarged (F := F)).index * (2 * (Nat.card L)^3) = Nat.card J₃ := by
  rw [← enlarged_card,Subgroup.index_mul_card]

end
end ACSP.Hurwitz.FiniteModel.Blocks
