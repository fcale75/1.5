import ACSP.SchwartzMaximum

/-! # The integral lattice is the unit ball of the maximum norm -/
namespace ACSP.Weil.Schwartz
noncomputable section
variable {E X : Type} [NormedField E] [TopologicalSpace X] [Nonempty X]
set_option maxHeartbeats 1800000

variable [IsUltrametricDist E]
local notation "O" => Hecke.integers E
open LatticeTest

omit [Nonempty X] in
theorem inclusion_injective :
    Function.Injective (residueMap (O) E X) := by
  intro f g h
  exact Subtype.ext (funext fun x => Subtype.ext (congrFun (congrArg Subtype.val h) x))

theorem maximum_integral (f : LatticeTest (O) X) :
    maximum (residueMap (O) E X f) ≤ 1 :=
  (maximum_le _ _).mpr (fun x => (f.val x).property)

theorem integral_of_maximum (f : Schwartz E X) (le : maximum f ≤ 1) :
    ∃ b : LatticeTest (O) X, residueMap (O) E X b = f := by
  let b : X → (O) := fun x => ⟨f.val x,(le_maximum f x).trans le⟩
  have lc : IsLocallyConstant b := by
    apply (IsLocallyConstant.iff_eventually_eq b).mpr
    intro x
    filter_upwards [f.property.1.eventually_eq x] with y h
    exact Subtype.ext h
  have supp : Function.support b = Function.support f.val := by
    ext x
    exact not_congr ⟨fun e => congrArg Subtype.val e, fun e => Subtype.ext e⟩
  exact ⟨⟨b,lc,by rw [supp]; exact f.property.2⟩,rfl⟩

theorem primitive_of_peak (f : Schwartz E X) (nz : f ≠ 0) :
    ∃ (a : E) (b : LatticeTest (O) X), ‖a‖ = maximum f ∧
      f = a • residueMap (O) E X b ∧ IsUnit (b.val (peak f)) := by
  let a := f.val (peak f)
  have na : a ≠ 0 := norm_pos_iff.mp (maximum_pos nz)
  have h : maximum (a⁻¹ • f) ≤ 1 := by
    rw [maximum_smul,norm_inv,show maximum f = ‖a‖ from rfl,inv_mul_cancel₀ (norm_ne_zero_iff.mpr na)]
  obtain ⟨b,hb⟩ := integral_of_maximum _ h
  refine ⟨a,b,rfl,by rw [hb,smul_inv_smul₀ na],?_⟩
  have one : b.val (peak f) = 1 := by
    apply Subtype.ext
    change (residueMap (O) E X b).val (peak f) = (1:E)
    rw [hb]
    exact inv_mul_cancel₀ na
  rw [one]
  exact isUnit_one

end
end ACSP.Weil.Schwartz
