import ACSP.HurwitzBlockAction

/-! # The direct product of the three plane groups -/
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

def vector : Triple →* (Fin 3 → L) where
  toFun x := ![x.1,x.2.1,x.2.2]
  map_one' := by funext i; fin_cases i <;> rfl
  map_mul' x y := by funext i; fin_cases i <;> rfl

def inclusion : Triple →* J₃ := embed.comp vector

theorem inclusion_injective : Function.Injective (inclusion (F := F)) := by
  rintro ⟨a,b,c⟩ ⟨d,e,f⟩ h
  have eq := embed_injective h
  have ha : a = d := congrFun eq 0
  have hb : b = e := congrFun eq 1
  have hc : c = f := congrFun eq 2
  rw [ha,hb,hc]

theorem left_eq : (inclusion (F := F)).comp left = axis 0 := by
  ext x : 1
  simp only [inclusion,axis,MonoidHom.comp_apply]
  apply congrArg embed
  funext i
  fin_cases i <;> rfl

theorem middle_eq : ((inclusion (F := F)).comp right).comp left = axis 1 := by
  ext x : 1
  simp only [inclusion,axis,MonoidHom.comp_apply]
  apply congrArg embed
  funext i
  fin_cases i <;> rfl

theorem right_eq : ((inclusion (F := F)).comp right).comp right = axis 2 := by
  ext x : 1
  simp only [inclusion,axis,MonoidHom.comp_apply]
  apply congrArg embed
  funext i
  fin_cases i <;> rfl

theorem triple_no [CharP k 2] (two : (2:F) ≠ 0) : NoAdd Triple k :=
  no_prod (no_add two) (no_prod (no_add two) (no_add two))

end
end ACSP.Hurwitz.FiniteModel.Blocks
