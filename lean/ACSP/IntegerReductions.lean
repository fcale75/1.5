import ACSP.IntegralRowLevel

/-! # Principal congruence subgroups defined by an integral representation -/
namespace ACSP.Arithmetic.Principal
open Matrix Levels
noncomputable section
variable {Γ T : Type} [Group Γ] [Fintype T] [DecidableEq T]
    (A : Γ →* Module.End ℤ (T → ℤ)) (n : ℕ+)

def reduction : Γ →* GL T (ZMod n.val) :=
  ((Int.castRingHom (ZMod n.val)).mapMatrix.toMonoidHom.comp
    (LinearMap.toMatrixAlgEquiv'.toMonoidHom.comp A)).toHomUnits

def subgroup : FiniteIndexNormalSubgroup Γ :=
  { toSubgroup := (reduction A n).ker }

theorem test (g : Γ) : g ∈ (subgroup A n).toSubgroup ↔
    ∀ j : T, ∃ y : T → ℤ, A g (Pi.single j 1) - Pi.single j 1 = n.val • y := by
  change reduction A n g = 1 ↔ _
  have e (i j : T) : (reduction A n g).val i j = (1 : GL T (ZMod n.val)).val i j ↔
      (n.val : ℤ) ∣ (A g (Pi.single j 1) - Pi.single j 1 : T → ℤ) i := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Pi.sub_apply,Int.cast_sub,sub_eq_zero]
    change ((A g (Pi.single j 1) i : ℤ) : ZMod n.val) = (1 : Matrix T T (ZMod n.val)) i j ↔ _
    simp only [Matrix.one_apply,Pi.single_apply,apply_ite (Int.cast : ℤ → ZMod n.val),
      Int.cast_one,Int.cast_zero]
  constructor
  · intro h j
    choose y hy using fun i => (e i j).mp (by rw [h])
    exact ⟨y,funext fun i => by rw [Pi.smul_apply,nsmul_eq_mul]; exact hy i⟩
  intro h
  apply Units.ext
  apply Matrix.ext
  intro i j
  obtain ⟨y,hy⟩ := h j
  exact (e i j).mpr (by rw [hy,Pi.smul_apply,nsmul_eq_mul]; exact dvd_mul_right _ _)

def kernel : Subgroup (Hat Γ) where
  carrier := {g | ∀ m : ℕ+, g.val (subgroup A m) = 1}
  one_mem' _ := rfl
  mul_mem' := by
    intro x y a b m
    change x.val (subgroup A m) * y.val (subgroup A m) = 1
    rw [a m,b m,one_mul]
  inv_mem' := by
    intro x a m
    change (x.val (subgroup A m))⁻¹ = 1
    rw [a m,inv_one]

end
end ACSP.Arithmetic.Principal
