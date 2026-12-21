import ACSP.IntegerReductions

/-! # The integral representation of the standard quaternionic lattice -/
namespace ACSP.Arithmetic.IntegralRows
open Topology Filter Hermitian Hermitian.QuaternionModel Module NumberField IsDedekindDomain HeightOneSpectrum
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    (B : QuaternionModel F D) (I : Type)
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "R" => RingOfIntegers.basis F
local notation "J" => Free.ChooseBasisIndex ℤ (𝓞 F)
local notation "T" => (I × Fin 4 × J)
variable [Fintype I] [DecidableEq I] (d : I → Fˣ)
local notation "H" => B.hermitian d
local notation "u" => embed B I
local notation "δ" => FiniteIsometries.diagonal B d
local notation "M" => FiniteIsometries.factors B d

local notation "U" => (LocalGroups.Box.level (standardBox B I d))
local notation "Γ" => lattice (FiniteIsometries.diagonal B d) (LocalGroups.Box.level (standardBox B I d))
open scoped Classical

def operator (g : Γ) : Module.End ℤ (T → ℤ) :=
  (restrict B d u (faithful B I) g.val (integral_action B I d _ g.property)
    (integral_action B I d _ ((Γ).inv_mem g.property))).choose.val.toLinearMap

theorem operator_apply (g : Γ) (x : T → ℤ) :
    u (operator B I d g x) = g.val.val (u x) :=
  ((restrict B d u (faithful B I) g.val (integral_action B I d _ g.property)
    (integral_action B I d _ ((Γ).inv_mem g.property))).choose_spec x).symm

def representation : Γ →* Module.End ℤ (T → ℤ) where
  toFun := operator B I d
  map_one' := by
    apply LinearMap.ext
    intro x
    apply faithful B I
    rw [operator_apply]
    rfl
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    apply faithful B I
    change u (operator B I d (g*h) x) = u (operator B I d g (operator B I d h x))
    rw [operator_apply,operator_apply,operator_apply]
    rfl

theorem representation_injective : Function.Injective (representation B I d) := by
  intro g h eq
  apply Subtype.ext
  apply Subtype.ext
  apply LinearEquiv.ext
  have e := IntegralRows.ext u (axes B I) g.val.val.toLinearMap h.val.val.toLinearMap (by
    intro x
    change g.val.val (u x) = h.val.val (u x)
    rw [← operator_apply,← operator_apply]
    exact congrArg (fun a : Module.End ℤ (T → ℤ) => u (a x)) eq)
  exact LinearMap.congr_fun e

variable [CharZero D]

theorem integer_column (g : Γ) (x : T → ℤ) (n : ℕ+) :
    (∃ y : T → ℤ, representation B I d g x - x = n.val • y) ↔
      ∃ y, (n.val:D)⁻¹ • (g.val.val (u x) - u x) = u y := by
  have nz : (n.val:D) ≠ 0 := Nat.cast_ne_zero.mpr n.ne_zero
  apply exists_congr
  intro y
  rw [inv_smul_eq_iff₀ nz,Nat.cast_smul_eq_nsmul]
  change operator B I d g x - x = n.val • y ↔ _
  rw [← (faithful B I).eq_iff,map_sub,map_nsmul,operator_apply]

end
end ACSP.Arithmetic.IntegralRows
