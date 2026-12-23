import ACSP.HurwitzRescaledPair

/-!
# Upper shears and the three Fourier operators generate

Removing the two upper shears in a coordinate exchange leaves
a lower shear. Their product supplies the lower scalar shear.
-/
namespace ACSP.Hurwitz.FiniteModel
open Module FixedLine
noncomputable section
variable {F k : Type} [Field F] [Field k]

open Sp Matrix
local notation "J₃" => GroupSp (Fin 3) F
local notation "M₃" => Matrix (Fin 3) (Fin 3) F

theorem lower_add (B C : M₃) (b : B.IsSymm) (d : C.IsSymm) :
    lower B b * lower C d = lower (B+C) (b.add d) := by
  apply Subtype.ext
  change fromBlocks 1 0 B 1 * fromBlocks 1 0 C 1 = fromBlocks 1 0 (B+C) 1
  simp [fromBlocks_multiply]

theorem generate (U : Subgroup J₃)
    (shear : ∀ B : M₃, ∀ h : B.IsSymm, upper B h ∈ U)
    (fourier : ∀ i, exchange F i ∈ U) : U = ⊤ := by
  let D (i : Fin 3) : M₃ := single i i 1
  have sym (i : Fin 3) : (D i).IsSymm := transpose_single _ _ _
  have lo (i : Fin 3) : lower (D i) (sym i) ∈ U := by
    let u := upper (-(D i)) (sym i).neg
    have a : u ∈ U := shear _ _
    have b : u * lower (D i) (sym i) * u ∈ U := fourier i
    have h := U.mul_mem (U.inv_mem a) (U.mul_mem b (U.inv_mem a))
    rwa [mul_inv_cancel_right,inv_mul_cancel_left] at h
  have e := U.mul_mem (U.mul_mem (lo 0) (lo 1)) (lo 2)
  rw [lower_add,lower_add] at e
  have sum : D 0 + D 1 + D 2 = (1 : F) • (1 : M₃) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D]
  apply one_lower shear (one_ne_zero (α := F))
  have id : lower (D 0 + D 1 + D 2) (((sym 0).add (sym 1)).add (sym 2)) =
      bottomScalar (Fin 3) (1 : F) :=
    Subtype.ext (congrArg (fun A : M₃ => fromBlocks 1 0 A 1) sum)
  exact id ▸ e

end
end ACSP.Hurwitz.FiniteModel
