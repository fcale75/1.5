import ACSP.HurwitzPlaneIndex

/-! # Parity of the index from the order formula -/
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

def OrderFormula (F : Type) [Field F] [Fintype F] : Prop :=
  let q := Fintype.card F
  Nat.card (GroupSp (Fin 3) F) =
    q^6 * (q^2+1) * (q^4+q^2+1) * (Nat.card (SpecialLinearGroup (Fin 2) F))^3

theorem odd_index (odd : Odd (Fintype.card F)) (count : OrderFormula F) :
    Odd (enlarged (F := F)).index := by
  let q := Fintype.card F
  obtain ⟨m,hm⟩ := odd
  have hq : q = 2*m+1 := hm
  have half : q^2+1 = 2*(2*(m^2+m)+1) := by rw [hq]; ring
  have e : (enlarged (F := F)).index = q^6 * (2*(m^2+m)+1) * (q^4+q^2+1) := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 * (Nat.card L)^3 by
      have : 0 < Nat.card L := Nat.card_pos
      positivity)
    rw [index_equation]
    change Nat.card J₃ = q^6 * (q^2+1) * (q^4+q^2+1) * (Nat.card L)^3 at count
    rw [count,half]
    ring
  rw [e]
  have ho : Odd q := ⟨m,hq⟩
  have even : Even (q^4 + q^2) := (show Odd (q^4) from ho.pow).add_odd (show Odd (q^2) from ho.pow)
  exact ((show Odd (q^6) from ho.pow).mul (show Odd (2*(m^2+m)+1) from ⟨_,rfl⟩)).mul
    (even.add_odd (show Odd (1:ℕ) from ⟨0,rfl⟩))

end
end ACSP.Hurwitz.FiniteModel.Blocks
