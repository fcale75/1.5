import ACSP.HurwitzFiniteSchrodinger

/-! # The sign in the partial Fourier transform

The exchange sends the pair in coordinate i to (-vᵢ,uᵢ).
The summation variable on the right becomes t-vᵢ.
-/

namespace ACSP.Hurwitz.FiniteModel
open Module FixedLine
noncomputable section
variable {F k : Type} [Field F] [Field k]

open Sp Matrix
local notation "J₃" => GroupSp (Fin 3) F
local notation "M₃" => Matrix (Fin 3) (Fin 3) F


local notation "W₃" => Vec (Fin 3) F

open Function

theorem exchange_pair (u v : Space F) (i : Fin 3) :
    act (exchange F i) (Sum.elim u v) =
      Sum.elim (update u i (-v i)) (update v i (u i)) := by
  rw [act,exchange_matrix,fromBlocks_mulVec]
  simp only [sub_mulVec,one_mulVec,neg_mulVec,single_mulVec,one_mul]
  ext (j|j) <;> by_cases e : j = i <;> simp [e]

theorem update_subtract (u v x : Space F) (i : Fin 3) (t : F) :
    update x i t - v = update (x - update v i (u i)) i (t - v i) := by
  ext j
  by_cases e : j = i <;> simp [e]

theorem update_dot (u v : Space F) (i : Fin 3) (t : F) :
    update u i t ⬝ᵥ v = u ⬝ᵥ v + (t-u i)*v i := by
  have eq : update u i t = u + Pi.single i (t-u i) := by
    ext j
    by_cases e : j = i <;> simp [e]
  rw [eq,add_dotProduct,single_dotProduct]

theorem phase_exchange (two : (2 : F) ≠ 0) (u v x : Space F) (i : Fin 3) (t : F) :
    -(x i * t) + phaseAt u v (update x i t) =
      phaseAt (update u i (-v i)) (update v i (u i)) x +
        -((x - update v i (u i)) i * (t-v i)) := by
  rw [phaseAt,phaseAt,dotProduct_comm u (update x i t),update_dot,update_dot,update_dot,
    dotProduct_comm u (update v i (u i)),update_dot,dotProduct_comm x u,dotProduct_comm v u,
    Pi.sub_apply,update_self]
  field_simp
  ring

end
end ACSP.Hurwitz.FiniteModel
