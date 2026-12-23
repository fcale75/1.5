import ACSP.OrbitSeparated
import Mathlib.RingTheory.Adjoin.Tower

/-! # The quotient of a proper variety by a finite étale relation

On affine opens the ring downstairs embeds into a finite module
extension of finite type over the field. Artin–Tate gives finite type.
-/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj LocalFrameMap
noncomputable section
variable {k : Type} [Field k] {X Y Z : Over (Spec (CommRingCat.of k))}
local notation "S" => Spec (CommRingCat.of k)
local notation "pt" => Over.mk (𝟙 S)
set_option maxHeartbeats 1800000

namespace OrbitMap

theorem artin_tate {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    [IsNoetherianRing A] (i : A →+* B) (j : B →+* C)
    (inj : Function.Injective j) (fin : j.Finite) (gen : (j.comp i).FiniteType) :
    i.FiniteType := by
  let := i.toAlgebra
  let := j.toAlgebra
  let := (j.comp i).toAlgebra
  have : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h : Algebra.FiniteType A C := gen
  have m : Module.Finite B C := fin
  exact ⟨fg_of_fg_of_fg A B C h.out m.fg_top inj⟩

set_option backward.isDefEq.respectTransparency.types false in
theorem finite_type (f : Y ⟶ X) [IsFinite f.left] [Surjective f.left]
    [AlgebraicGeometry.IsReduced X.left] [LocallyOfFiniteType Y.hom] :
    LocallyOfFiniteType X.hom := by
  have := IsSchemeTheoreticallyDominant.of_isDominant f.left
  have : LocallyOfFiniteType (f.left ≫ X.hom) := by rw [Over.w]; infer_instance
  constructor
  intro U hU V hV e
  have : IsNoetherianRing Γ(S, U) := IsLocallyNoetherian.component_noetherian ⟨U,hU⟩
  refine artin_tate _ (f.left.app V).hom (f.left.app_injective V) (f.left.finite_app V hV) ?_
  change ((X.hom.appLE U V e ≫ f.left.app V).hom).FiniteType
  rw [f.left.app_eq_appLE,Scheme.Hom.appLE_comp_appLE]
  exact (f.left ≫ X.hom).finiteType_appLE hU (hV.preimage f.left) _

theorem variety (f : Y ⟶ X) [IsFinite f.left] [Etale f.left] [Surjective f.left]
    [AlgebraicGeometry.IsIntegral Y.left] [IsProper Y.hom] :
    IsProper X.hom ∧ AlgebraicGeometry.IsIntegral X.left := by
  have i := integral f
  have := separated f
  have := finite_type f
  exact ⟨proper f,i⟩

end OrbitMap

end
end ACSP.Inversion.ProjectivePair.Cech
