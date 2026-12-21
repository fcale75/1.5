import Mathlib.AlgebraicGeometry.Sites.Etale
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.Algebra.Module.ZMod
/-! # Prime-field cohomology on the big étale site of schemes -/
namespace ACSP.Picard.Etale
open CategoryTheory Abelian AlgebraicGeometry Opposite
noncomputable section
abbrev site := Scheme.etaleTopology.{0}
abbrev Sheaves := Sheaf site Ab.{1}
set_option maxHeartbeats 1600000

local instance groth : IsGrothendieckAbelian.{1} Sheaves := by
  have : EssentiallySmall.{1} Scheme.{0} := inferInstance
  exact Sheaf.isGrothendieckAbelian_of_essentiallySmall site Ab.{1}

def freeObjects : Scheme.{0} ⥤ Sheaves :=
  uliftYoneda.{1} ⋙ (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free ⋙
    presheafToSheaf site Ab.{1}

def coefficients (ℓ : ℕ) : Ab.{1} := AddCommGrpCat.of (ULift.{1} (ZMod ℓ))

def cohomology (ℓ n : ℕ) : Scheme.{0}ᵒᵖ ⥤ Ab.{1} :=
  (Functor.flip (freeObjects.op ⋙ extFunctor.{1} n)).obj
    ((constantSheaf site Ab.{1}).obj (coefficients ℓ))

variable (ℓ n : ℕ)

theorem killed_coefficients : ℓ • 𝟙 (coefficients ℓ) = 0 := by
  apply AddCommGrpCat.hom_ext
  rw [AddCommGrpCat.hom_nsmul]
  ext x
  change ℓ • (x : ULift.{1} (ZMod ℓ)) = 0
  apply ULift.down_injective
  change ℓ • x.down = (0 : ZMod ℓ)
  rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]

theorem killed_sheaf : ℓ • 𝟙 ((constantSheaf site Ab.{1}).obj (coefficients ℓ)) = 0 := by
  rw [← (constantSheaf site Ab.{1}).map_id,← (constantSheaf site Ab.{1}).map_nsmul,killed_coefficients,Functor.map_zero]

abbrev group (X : Scheme.{0}) := ((cohomology ℓ n).obj (op X))

theorem ext_killed {D C : Sheaves} (h : ℓ • 𝟙 C = 0) (x : Ext.{1} D C n) :
    ℓ • x = 0 := by
  have eq (r : ℕ) : r • x = (x : Ext.{1} D C n).comp (Ext.mk₀ (r • 𝟙 C)) (add_zero n) := by
    induction r with
    | zero => rw [zero_smul,zero_smul,Ext.mk₀_zero,Ext.comp_zero]
    | succ r ih =>
      rw [succ_nsmul,succ_nsmul,Ext.mk₀_add,Ext.comp_add,Ext.comp_mk₀_id,ih]
  rw [eq,h,Ext.mk₀_zero,Ext.comp_zero]

theorem killed (X : Scheme.{0}) (x : group ℓ n X) : ℓ • x = 0 :=
  ext_killed ℓ n (D := freeObjects.obj X) (killed_sheaf ℓ) x

scoped instance primeModule (X : Scheme.{0}) : Module (ZMod ℓ) (group ℓ n X) :=
  AddCommGroup.zmodModule (killed ℓ n X)

variable {X Y Z : Scheme.{0}}

def pull (f : X ⟶ Y) : group ℓ n Y →ₗ[ZMod ℓ] group ℓ n X :=
  ((cohomology ℓ n).map f.op).hom.toZModLinearMap ℓ

theorem identity (x : group ℓ n X) : pull ℓ n (𝟙 X) x = x := by
  change ((cohomology ℓ n).map (𝟙 (op X))) x = x
  rw [(cohomology ℓ n).map_id]
  rfl

theorem compose (f : X ⟶ Y) (g : Y ⟶ Z) (x : group ℓ n Z) :
    pull ℓ n f (pull ℓ n g x) = pull ℓ n (f ≫ g) x := by
  change _ = ((cohomology ℓ n).map (g.op ≫ f.op)) x
  rw [(cohomology ℓ n).map_comp]
  rfl

end
end ACSP.Picard.Etale
