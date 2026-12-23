import ACSP.HurwitzFrameMatrix

/-! # The order of the symplectic group over a finite field -/
namespace ACSP.Hurwitz.SymplecticCount
open Matrix Sp
noncomputable section
variable {F : Type} [Field F] {n : ℕ}
local notation "I" => Fin n ⊕ Fin n
local notation "V" => Vec (Fin n) F
local notation "M" => Matrix I I F

def fromPairs (x : Fin n → V × V) : M :=
  Matrix.of (Sum.elim (fun i => (x i).2) (fun i => (x i).1))

def rowEquiv : GroupSp (Fin n) F ≃ Frame (standard F n) n where
  toFun g := ⟨rows g.val,(rows_iff _).mp g.property⟩
  invFun x := ⟨fromPairs x.val,(rows_iff _).mpr x.property⟩
  left_inv g := by
    apply Subtype.ext
    apply Matrix.ext
    rintro (i|i) j <;> rfl
  right_inv _ := rfl

theorem symplectic_order [Finite F] :
    Nat.card (GroupSp (Fin n) F) = frameNumber (Nat.card F) n := by
  rw [Nat.card_congr rowEquiv]
  apply frame_count _ standard_alt standard_nd
  change Nat.card (I → F) = _
  rw [Nat.card_fun,Nat.card_sum,Nat.card_fin,two_mul]

end
end ACSP.Hurwitz.SymplecticCount
