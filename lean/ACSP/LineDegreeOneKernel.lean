import ACSP.LinePowerFiltration
import ACSP.RigidBundleScalar

/-! # A section of degree one vanishing at the origin is a multiple of u -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace
open ACSP.Arithmetic.HamiltonSplit LocalFrameMap RationalValue
noncomputable section
variable {k P : Type} [Field k] [Zero P] {X : Scheme.{0}} {U V : X.Opens}
    {p : X ⟶ Spec (CommRingCat.of k)} {r : P → (Spec (CommRingCat.of k) ⟶ X)}
    {M N L : X.Modules}
set_option maxHeartbeats 1800000

open scoped Classical
variable {E : ℕ → X.Modules}

namespace SectionPowers
variable (D : SectionPowers p r E)

def constantAction (s : Γ(E 0,⊤)) : E 1 ⟶ E 1 :=
  show SheafOfModules.Hom _ _ from ⟨{
    app := fun V => ModuleCat.ofHom ((D.pair 0).mul V.unop (LocalFrameMap.res (E 0) le_top s))
    naturality := by
      intro V W i
      ext x
      have a := (D.pair 0).natural (leOfHom i.unop) (LocalFrameMap.res (E 0) le_top s) x
      unfold LocalFrameMap.res at a
      rw [SectionProduct.restrict_twice] at a
      exact a }⟩

theorem action_top (s : Γ(E 0,⊤)) :
    (D.constantAction s).app ⊤ D.unit = (D.pair 0).mul ⊤ s D.unit := by
  change (D.pair 0).mul ⊤ ((E 0).presheaf.map (𝟙 (Opposite.op ⊤)) s) D.unit = _
  rw [(E 0).presheaf.map_id]
  rfl

variable [AlgebraicGeometry.IsIntegral X] [JacobsonSpace X] [UniversallyClosed p]

theorem vanishing_multiple (simple : (D.basis 1).DividesAtZero D.unit)
    (s : Sections p (E 1) ⊤) (van : D.read 1 0 (U := ⊤) trivial s = 0) :
    ∃ c : k, s = c • D.unit := by
  obtain ⟨t,ht⟩ := (PointFrames.divide_global (D.basis 0) (D.basis 1) (D.basis 1)
    (D.pair 0) D.unit D.zero simple s).mp ((D.read_zero _ _ _ _).mp van)
  obtain ⟨c,hc⟩ := constant_endomorphism ((D.basis 1).rat 0)
    (D.basis 1).free (D.constantAction t)
  refine ⟨c,?_⟩
  rw [← ht,← D.action_top,hc]
  rfl

end SectionPowers
end
end ACSP.Inversion.ProjectivePair.Cech
