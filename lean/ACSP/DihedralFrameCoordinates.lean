import ACSP.DihedralFrame

/-! # The integral coordinate formulas for the reflection and the unipotent -/
namespace ACSP.Hermitian.Form.UnitPair
open Module Isotropic
noncomputable section
variable {D V : Type} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module D V]
    {H : Form D V} {P : H.UnitPair} {z : V} {m : ℕ}
local notation "J" => Fin 3 ⊕ Fin m
local notation "v" => Pi.basisFun D (Fin 3 ⊕ Fin m)
local notation "v₀" => Pi.basisFun D (Fin 3 ⊕ Fin m) (Sum.inl 0)
local notation "v₁" => Pi.basisFun D (Fin 3 ⊕ Fin m) (Sum.inl 1)
local notation "v₂" => Pi.basisFun D (Fin 3 ⊕ Fin m) (Sum.inl 2)
namespace Frame
variable (A : P.Frame m) (x : (Fin 3 ⊕ Fin m) → D)

theorem read (i : J) : H.h (A.f x) (A.f ((v) i)) = x (swap m i) := by
  rw [A.gram]
  simp [Pi.basisFun_apply,Pi.single_apply,apply_ite (star : D → D),mul_ite]

theorem first_pair : H.h (A.f x) P.first = x (.inl 1) := by
  rw [← A.unit,A.read]
  simp [swap,Equiv.swap_apply_def]

theorem second_pair : H.h (A.f x) P.second = x (.inl 1) - x (.inl 2) := by
  have e : P.second = P.first - P.e := by rw [UnitPair.e,sub_sub_cancel]
  rw [e,H.sub_right,A.first_pair,← A.axis,A.read]
  simp [swap]

variable [CharZero D]

theorem reflection_coords :
    P.s₀.val (A.f x) = A.f (x - (x (.inl 1) * 2) • (v₁)) := by
  rw [s₀,unit_formula P.left,A.first_pair,map_sub,map_smul,A.unit]

theorem unipotent_coords :
    P.U.val (A.f x) = A.f (x + (x (.inl 2) * 2) • (v₁) -
      ((x (.inl 1) + x (.inl 2)) * 2) • (v₀)) := by
  change P.s₁.val (P.s₀.val (A.f x)) = _
  rw [s₀,unit_formula P.left,A.first_pair,s₁,unit_formula P.right,
    H.sub_left,H.mul,P.mixed,mul_one,A.second_pair,map_sub,map_add,map_smul,
    map_smul,A.unit,A.axis,UnitPair.e]
  simp only [mul_two,add_smul,sub_smul,smul_sub]
  abel

end Frame
end
end ACSP.Hermitian.Form.UnitPair
