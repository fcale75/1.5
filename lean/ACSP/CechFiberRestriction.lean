import ACSP.CechFirstComposition
import ACSP.GeometricFiberTest

/-! # Restriction along a section of the projection

The composite with the degree-one injection is evaluation of the
direct image on the section. In particular restriction is defined on
all of the upstairs group by pullback along the section. -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts
variable {X Y : Scheme.{0}} {k : Type} [Field k]
    {o : X} {w : Y} {s : X ⟶ X} {v : Y ⟶ Y}
    (p : X ⟶ Spec (CommRingCat.of k)) (D : Atlas X s o) (E : Atlas Y v w)
    {π : Y ⟶ X} {L : Y.Modules} {M : X.Modules} [CharP k 2]

set_option maxHeartbeats 800000

namespace FiberInclusion
variable (a : FiberInclusion π L M) (vanM : affineAcyclic M)

def restriction : firstCohomology (π ≫ p) E L →ₗ[k] firstCohomology p D M :=
  pullFirstOver (show a.i ≫ π ≫ p = p by rw [← Category.assoc,a.sec,Category.id_comp])
    E D vanM (alongSection a.e)

theorem restriction_edge (vanL : affineAcyclic L)
    (x : firstCohomology p D ((Scheme.Modules.pushforward π).obj L)) :
    a.restriction p D E vanM ((firstEdge p D E π L vanL).val x) =
      firstMap p D a.eval x := by
  let h : a.i ≫ π ≫ p = p := by rw [← Category.assoc,a.sec,Category.id_comp]
  let P := (Scheme.Modules.pushforward π).obj L
  have e : (firstEdge p D E π L vanL).val x =
      pullFirstOver (show π ≫ p = π ≫ p from rfl) D E vanL (𝟙 P) x := by
    change _ = (firstEdge p D E π L vanL).val (firstMap p D (𝟙 P) x)
    rw [firstMap_identity]
  rw [e]
  refine (pullFirstOver_comp D E D rfl h (Category.id_comp p) a.sec vanL vanM
    (𝟙 P) (alongSection a.e) x).trans ?_
  rw [pullFirstOver_identity,Category.id_comp,Category.assoc]
  rfl

end FiberInclusion

end
end ACSP.Inversion.ProjectivePair.Cech

