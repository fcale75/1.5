import ACSP.LiftedRoot

/-! # The normalized cocycle on the rank-one torus -/
namespace ACSP.Sp
open Matrix Kernel Kernel.CircleExtension
open scoped Matrix commutatorElement
noncomputable section
variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]

namespace RankOne
open Kernel.Relations
variable [CharZero K] (i : I)
local notation "H" => GroupSp I K

variable [MeasurableSpace (GroupSp I K)] (c : localCocycles (GroupSp I K))
local notation "M" => CircleExtension c

local notation "Z" => symbol i (QuotientAddGroup.mk' (borelBoundaries (1 : Unit →* H)) c)

theorem torus_base (a : Kˣ) : (T i c a).base = h i a :=
  (base_realize c _).trans (torus_value i a)

theorem symbol_word (a b : Kˣ) :
    Z a b = (T i c a * T i c b * (T i c (a*b))⁻¹).coord := by
  change (realize c (torusWord i a * torusWord i b * (torusWord i (a*b))⁻¹)).coord = _
  rw [map_mul,map_mul,map_inv]
  rfl

theorem symbol_coord (a b : Kˣ) :
    Z a b = (T i c a).coord + (T i c b).coord - c.val (h i a,h i b) -
      (T i c (a*b)).coord := by
  let z := realize c (relation i a b).val
  have one : z.base = 1 := (base_realize c _).trans
    (show projection (H) (relation i a b).val = 1 from (relation i a b).property)
  have eq : z * T i c (a*b) = T i c a * T i c b := by
    change realize c (torusWord i a * torusWord i b * (torusWord i (a*b))⁻¹) * _ = _
    rw [map_mul,map_inv,map_mul]
    unfold T
    rw [inv_mul_cancel_right]
  have e := congrArg CircleExtension.coord eq
  rw [coord_mul,one,c.property.2.1,sub_zero,coord_mul,torus_base,torus_base] at e
  exact eq_sub_of_add_eq e

theorem cocycle_rep (a b d : Kˣ) : Z a b + Z (a*b) d = Z b d + Z a (b*d) := by
  rw [symbol_coord,symbol_coord,symbol_coord,symbol_coord,mul_assoc,← h_mul,← h_mul]
  have e := c.property.2.2.2.1 (h i a) (h i b) (h i d)
  rw [eq_sub_of_add_eq e]
  abel

theorem normalized_rep (a : Kˣ) : Z 1 a = 0 ∧ Z a 1 = 0 := by
  have e : h i (1:Kˣ) = 1 := by rw [← torus_base i c,t_one]; rfl
  rw [symbol_coord,symbol_coord,t_one,one_mul,mul_one,e,c.property.2.1,c.property.2.2.1]
  change 0 + _ - 0 - _ = 0 ∧ _ + 0 - 0 - _ = 0
  simp

theorem symbol_cocycle (z : BorelKernel (1 : Unit →* H)) (a b d : Kˣ) :
    symbol i z a b + symbol i z (a*b) d = symbol i z b d + symbol i z a (b*d) := by
  obtain ⟨u,rfl⟩ := QuotientAddGroup.mk'_surjective (borelBoundaries (1 : Unit →* H)) z
  exact cocycle_rep i u a b d

theorem symbol_normalized (z : BorelKernel (1 : Unit →* H)) (a : Kˣ) :
    symbol i z 1 a = 0 ∧ symbol i z a 1 = 0 := by
  obtain ⟨u,rfl⟩ := QuotientAddGroup.mk'_surjective (borelBoundaries (1 : Unit →* H)) z
  exact normalized_rep i u a

end RankOne

end
end ACSP.Sp

