import ACSP.CechSectionQuotient
import ACSP.CechAcyclicShift

/-! # Scalars on first sheaf cohomology

Use Ext in sheaves of abelian groups, with the scalar action induced by
multiplication on the coefficient sheaf.
-/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian
noncomputable section
local instance hasExtForFirst (X : Scheme.{0}) :
    HasExt.{1} (TopCat.Sheaf AddCommGrpCat.{0} X) := HasExt.standard _
variable {X : Scheme.{0}} {k : Type} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (N : X.Modules)

abbrev firstExt (N : X.Modules) :=
  Ext.{1} (wholeObject X).A ((additiveSheaf X).obj N) 1

def extScalar (a : k) (z : firstExt N) : firstExt N :=
  z.comp (Ext.mk₀ ((additiveSheaf X).map (scalarMap p N a))) (add_zero 1)

theorem extScalar_one (z : firstExt N) : extScalar p N 1 z = z := by
  have h : scalarMap p N 1 = 𝟙 N := by
    ext U x
    exact one_smul k (show Sections p N U from x)
  rw [extScalar,h,CategoryTheory.Functor.map_id,Ext.comp_mk₀_id]

theorem extScalar_mul (a b : k) (z : firstExt N) :
    extScalar p N (a*b) z = extScalar p N a (extScalar p N b z) := by
  have h : scalarMap p N (a*b) = scalarMap p N b ≫ scalarMap p N a := by
    ext U x
    exact mul_smul a b (show Sections p N U from x)
  unfold extScalar
  rw [Ext.comp_assoc_of_second_deg_zero,Ext.mk₀_comp_mk₀,h,Functor.map_comp]

theorem extScalar_add (a b : k) (z : firstExt N) :
    extScalar p N (a+b) z = extScalar p N a z + extScalar p N b z := by
  have h : scalarMap p N (a+b) = scalarMap p N a + scalarMap p N b := by
    ext U x
    exact add_smul a b (show Sections p N U from x)
  unfold extScalar
  have add : (additiveSheaf X).map (scalarMap p N a + scalarMap p N b) =
      (additiveSheaf X).map (scalarMap p N a) + (additiveSheaf X).map (scalarMap p N b) := rfl
  rw [h,add,Ext.mk₀_add,Ext.comp_add]

theorem extScalar_at_zero (a : k) : extScalar p N a 0 = 0 := by
  rw [extScalar,Ext.zero_comp]

theorem extScalar_zero (x : firstExt N) : extScalar p N 0 x = 0 := by
  have h := extScalar_add p N 0 0 x
  rw [zero_add] at h
  exact add_left_cancel ((add_zero _).trans h) |>.symm

/-- The first cohomology group with its ground field specified by p. -/
def sheafFirst (_p : X ⟶ Spec (CommRingCat.of k)) (N : X.Modules) := firstExt N

instance sheafFirst_group : AddCommGroup (sheafFirst p N) :=
  inferInstanceAs (AddCommGroup (firstExt N))

instance sheafFirst_module : Module k (sheafFirst p N) where
  smul := extScalar p N
  one_smul := extScalar_one p N
  mul_smul := extScalar_mul p N
  add_smul := extScalar_add p N
  smul_add a x y := Ext.add_comp (show firstExt N from x) (show firstExt N from y)
    (Ext.mk₀ ((additiveSheaf X).map (scalarMap p N a))) (add_zero 1)
  smul_zero := extScalar_at_zero p N
  zero_smul := extScalar_zero p N

end
end ACSP.Inversion.ProjectivePair.Cech
