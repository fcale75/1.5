import ACSP.FirstCechToSheaf
import ACSP.CechAcyclicShift

/-! # Dimensions of sheaf cohomology in all degrees

Use Ext in sheaves of abelian groups, with the scalar action induced by
multiplication on the coefficient sheaf.
-/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian
noncomputable section
local instance hasExtForEuler (X : Scheme.{0}) :
    HasExt.{1} (TopCat.Sheaf AddCommGrpCat.{0} X) := HasExt.standard _
variable {X : Scheme.{0}} {k : Type} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (N : X.Modules) (n : ℕ)

abbrev higherExt (N : X.Modules) (n : ℕ) :=
  Ext.{1} (wholeObject X).A ((additiveSheaf X).obj N) n

def higherScalar (a : k) (z : higherExt N n) : higherExt N n :=
  z.comp (Ext.mk₀ ((additiveSheaf X).map (scalarMap p N a))) (add_zero n)

theorem higherScalar_one (z : higherExt N n) : higherScalar p N n 1 z = z := by
  have h : scalarMap p N 1 = 𝟙 N := by
    ext U x
    exact one_smul k (show Sections p N U from x)
  rw [higherScalar,h,CategoryTheory.Functor.map_id,Ext.comp_mk₀_id]

theorem higherScalar_mul (a b : k) (z : higherExt N n) :
    higherScalar p N n (a*b) z = higherScalar p N n a (higherScalar p N n b z) := by
  have h : scalarMap p N (a*b) = scalarMap p N b ≫ scalarMap p N a := by
    ext U x
    exact mul_smul a b (show Sections p N U from x)
  unfold higherScalar
  rw [Ext.comp_assoc_of_second_deg_zero,Ext.mk₀_comp_mk₀,h,Functor.map_comp]

theorem higherScalar_add (a b : k) (z : higherExt N n) :
    higherScalar p N n (a+b) z = higherScalar p N n a z + higherScalar p N n b z := by
  have h : scalarMap p N (a+b) = scalarMap p N a + scalarMap p N b := by
    ext U x
    exact add_smul a b (show Sections p N U from x)
  unfold higherScalar
  have add : (additiveSheaf X).map (scalarMap p N a + scalarMap p N b) =
      (additiveSheaf X).map (scalarMap p N a) + (additiveSheaf X).map (scalarMap p N b) := rfl
  rw [h,add,Ext.mk₀_add,Ext.comp_add]

theorem higherScalar_at_zero (a : k) : higherScalar p N n a 0 = 0 := by
  rw [higherScalar,Ext.zero_comp]

theorem higherScalar_zero (x : higherExt N n) : higherScalar p N n 0 x = 0 := by
  have h := higherScalar_add p N n 0 0 x
  rw [zero_add] at h
  exact add_left_cancel ((add_zero _).trans h) |>.symm

/-- Cohomology with its ground field specified by p. -/
def sheafGroup (_p : X ⟶ Spec (CommRingCat.of k)) (N : X.Modules) (n : ℕ) := higherExt N n

scoped instance sheafGroup_group : AddCommGroup (sheafGroup p N n) :=
  inferInstanceAs (AddCommGroup (higherExt N n))

scoped instance sheafGroup_module : Module k (sheafGroup p N n) where
  smul := higherScalar p N n
  one_smul := higherScalar_one p N n
  mul_smul := higherScalar_mul p N n
  add_smul := higherScalar_add p N n
  smul_add a x y := Ext.add_comp (show higherExt N n from x) (show higherExt N n from y)
    (Ext.mk₀ ((additiveSheaf X).map (scalarMap p N a))) (add_zero n)
  smul_zero := higherScalar_at_zero p N n
  zero_smul := higherScalar_zero p N n

def dimension : ℕ := Module.finrank k (sheafGroup p N n)

def forgetGroup : sheafGroup p N n ≃ sheafCohomology N n := Equiv.refl _

def degreeOne : sheafGroup p N 1 ≃ₗ[k] sheafFirst p N :=
  LinearEquiv.refl k (sheafGroup p N 1)

theorem dimension_zero [FiniteDimensional k (sheafGroup p N n)] :
    dimension p N n = 0 ↔ Subsingleton (sheafCohomology N n) := by
  rw [dimension,Module.finrank_zero_iff]
  exact (forgetGroup p N n).subsingleton_congr

end
end ACSP.Inversion.ProjectivePair.Cech

