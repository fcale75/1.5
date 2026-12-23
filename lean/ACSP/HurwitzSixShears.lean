import ACSP.HurwitzShearDirections

/-! # Generation from six transvections and the cusp rotation -/

namespace ACSP.Hurwitz.FiniteModel
open Module FixedLine
noncomputable section
variable {F k : Type} [Field F] [Fintype F] [Field k]

open Sp Matrix
local notation "J₃" => GroupSp (Fin 3) F
local notation "M₃" => Matrix (Fin 3) (Fin 3) F

open Sp.Parameter

variable {G : Type} [Group G] [CharP k 2]

open Words Presentation LevelSpace
open scoped commutatorElement
local notation "W₃" => Vec (Fin 3) F

def available (U : Subgroup (GroupSp (Fin 3) F)) : AddSubmonoid M₃ where
  carrier := {B | ∃ h : B.IsSymm, upper B h ∈ U}
  zero_mem' := by
    refine ⟨Matrix.isSymm_zero,?_⟩
    have eq : upper (0 : M₃) Matrix.isSymm_zero = 1 :=
      Subtype.ext Matrix.fromBlocks_one
    rw [eq]
    exact U.one_mem
  add_mem' := by
    rintro x y ⟨hx,u⟩ ⟨hy,v⟩
    exact ⟨hx.add hy,by rw [upper_add x y hx hy]; exact U.mul_mem u v⟩

omit [Fintype F] in
theorem exchange_scalar :
    reversedExchange F * topScalar (Fin 3) (-1 : F) =
      bottomScalar (Fin 3) (1 : F) * reversedExchange F := by
  apply Subtype.ext
  change fromBlocks 0 (-(reverseThree F)) (reverseThree F) 0 *
    fromBlocks 1 ((-1 : F) • (1 : M₃)) 0 1 =
    fromBlocks 1 0 ((1 : F) • (1 : M₃)) 1 *
      fromBlocks 0 (-(reverseThree F)) (reverseThree F) 0
  simp [fromBlocks_multiply]

variable {p : ℕ} [Fact p.Prime] (U : Subgroup (GroupSp (Fin 3) (ZMod p)))
    (six : ∀ i, trv (Sum.elim (directions (ZMod p) i) 0) (-1) ∈ U)

include six in
theorem all_upper (B : Matrix (Fin 3) (Fin 3) (ZMod p)) (sym : B.IsSymm) :
    upper B sym ∈ U := by
  have mem : B ∈ available U := by
    rw [← six_squares B sym]
    apply AddSubmonoid.sum_mem
    intro i _
    have single : squareMatrix (directions (ZMod p) i) ∈ available U :=
      ⟨square_sym _,by rw [top_transvection]; exact six i⟩
    have h := (available U).nsmul_mem single (weights B i).val
    rwa [← Nat.cast_smul_eq_nsmul (ZMod p),ZMod.natCast_zmod_val] at h
  obtain ⟨_,h⟩ := mem
  exact h

include six in
theorem six_generate (rot : reversedExchange (ZMod p) ∈ U) : U = ⊤ := by
  apply one_lower (all_upper U six) (one_ne_zero (α := ZMod p))
  have h : topScalar (Fin 3) (-1 : ZMod p) ∈ U := all_upper U six _ _
  have m := U.mul_mem (U.mul_mem rot h) (U.inv_mem rot)
  rwa [exchange_scalar,mul_inv_cancel_right] at m

end
end ACSP.Hurwitz.FiniteModel
