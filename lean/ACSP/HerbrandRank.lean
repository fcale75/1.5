import ACSP.HerbrandAction
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-! # A family of independent elements of full rank has finite index -/
namespace ACSP.Herbrand
noncomputable section
open Module
local notation "Z" => Multiplicative ℤ
variable {A B : Type} [CommGroup A] [CommGroup B]

theorem rank_sequence [Group.FG A] (f : A →* B) :
    finrank ℤ (Additive A) = finrank ℤ (Additive f.range) + finrank ℤ (Additive f.ker) := by
  have : Module.Finite ℤ (Additive A) := Module.Finite.iff_addGroup_fg.mpr inferInstance
  let l := (MonoidHom.toAdditive f).toIntLinearMap
  have eq := l.ker.finrank_quotient_add_finrank
  rw [l.quotKerEquivRange.finrank_eq] at eq
  exact eq.symm

theorem rank_pi (X : Type) [Fintype X] :
    finrank ℤ (Additive (X → Z)) = Fintype.card X := by
  let e : Additive (X → Z) ≃+ (X → ℤ) :=
    (AddEquiv.funAdditive X Z).trans
      (AddEquiv.piCongrRight fun _ => AddEquiv.additiveMultiplicative ℤ)
  rw [e.toIntLinearEquiv.finrank_eq,Module.finrank_pi]

theorem full_rank [Group.FG A] {X : Type} [Fintype X] (i : (X → Z) →* A)
    (inj : Function.Injective i) (bound : finrank ℤ (Additive A) ≤ Fintype.card X) :
    i.range.FiniteIndex := by
  have : Module.Finite ℤ (Additive A) := Module.Finite.iff_addGroup_fg.mpr inferInstance
  let l := (MonoidHom.toAdditive i).toIntLinearMap
  have eq := l.range.finrank_quotient_add_finrank
  rw [← (LinearEquiv.ofInjective l (show Function.Injective l from inj)).finrank_eq,
    rank_pi] at eq
  have z : finrank ℤ (Additive A ⧸ l.range) = 0 := by omega
  have fin := Module.finite_of_fg_torsion _ (Module.finrank_eq_zero_iff_isTorsion.mp z)
  exact ⟨show Nat.card (Additive A ⧸ l.range) ≠ 0 from Nat.card_pos.ne'⟩

theorem rank_bound [Group.FG A] {X : Type} [Fintype X] (f : A →* (X → Z)) :
    finrank ℤ (Additive A) ≤ Fintype.card X + finrank ℤ (Additive f.ker) := by
  rw [rank_sequence f,← rank_pi X]
  have : Module.Finite ℤ (Additive (X → Z)) := Module.Finite.iff_addGroup_fg.mpr inferInstance
  exact Nat.add_le_add_right (LinearMap.finrank_le_finrank_of_injective
    (f := (MonoidHom.toAdditive f.range.subtype).toIntLinearMap) Subtype.val_injective) _

end
end ACSP.Herbrand
