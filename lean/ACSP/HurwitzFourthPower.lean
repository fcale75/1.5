import ACSP.HurwitzTransportWeil

/-!
# Recovering the extra row from the first twisted matrix

The inverse matrix contains the inverse cubic multiplier.
Taking fourth powers preserves that multiplier, so multiplying
by its square restores the required twist.
-/

namespace ACSP.Hurwitz.FiniteModel
open Module FixedLine
noncomputable section
variable {F k : Type} [Field F] [Fintype F] [Field k]

open Sp Matrix
local notation "J₃" => GroupSp (Fin 3) F
local notation "M₃" => Matrix (Fin 3) (Fin 3) F

open Sp.Parameter

variable {G : Type} [Group G] [CharP k 2]


variable [PerfectRing k 2]

omit [Fintype F] [PerfectRing k 2] in
theorem point_fixed (r : k ≃+* k) : changeEven r (point F k) = point F k := by
  apply Subtype.ext
  funext x
  change r (delta F k x) = delta F k x
  unfold delta
  split <;> simp

theorem mass_square (C : CentralQuotient F G) (D : Formulas F k) (g : G) (x : Space F) :
    (evenAction C (other D) g (point F k)).val x =
      ((evenAction C D g (point F k)).val x)^2 := by
  have e := change_even_action D (other D) (frobeniusEquiv k 2) (conjugate_other D) C g (point F k)
  rw [point_fixed] at e
  exact congrFun (congrArg (fun v : Y F k => v.val) e.symm) x

open LevelSpace Words Presentation Machine
local notation "K" => ZMod 5
variable {N : Subgroup H} [N.Normal] (R : Reduction N G)
    (C : CentralQuotient K G) (D : Formulas K k) {t : k} (root : t^2+t+1 = 0)

def inverseValue (g : H) (x : Space K) :=
  (show Y K k from (evenTwist R C D root).ρ g⁻¹ (point K k)).val x

omit [N.Normal] [PerfectRing k 2] in
theorem inverse_scale (g : H) (x : Space K) :
    character t root g * inverseValue R C D root g x =
      (evenAction C D (R.p g)⁻¹ (point K k)).val x := by
  change character t root g * (character t root g⁻¹ *
    (evenAction C D (R.p g⁻¹) (point K k)).val x) = _
  rw [← mul_assoc,← map_mul,mul_inv_cancel,map_one,one_mul,map_inv]

omit [N.Normal] in
theorem fourth_power (g : H) (x : Space K) (s : k) :
    character t root g *
        (s * (evenAction C (other (other D)) (R.p g)⁻¹ (point K k)).val x) =
      s * (character t root g ^ 2 * inverseValue R C D root g x ^ 4) := by
  have cube : character t root g ^ 3 = 1 := by
    change (t ^ (cubic g).toAdd.val)^3 = 1
    rw [pow_right_comm,cube_scalar t root,one_pow]
  rw [mass_square,mass_square,← inverse_scale R C D root g x,← pow_mul,
    show 2 * 2 = 4 by decide,mul_pow,show character t root g ^ 4 = character t root g by
      rw [show 4 = 3 + 1 by decide,pow_succ,cube,one_mul]]
  ring


end
end ACSP.Hurwitz.FiniteModel
