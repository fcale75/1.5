import ACSP.OddPointDetection

/-! # One isomorphism for L determines isomorphisms at all odd levels -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory MonObj
open LocalFrameMap
noncomputable section

variable {k : Type} [Field k] {X : Over (Spec (CommRingCat.of k))} [GrpObj X]

set_option maxHeartbeats 800000

namespace OddCohomology
open scoped Classical


variable [IsProper X.hom] [IsReduced X.left] [IsAlgClosed k]
    {G : Type} [AddCommGroup G]
    {u : Multiplicative G ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)}
    {O : Type} [Semiring O] {ev : O →+* AddMonoid.End G}
    {v : O} {f : X ⟶ X} (r : realizes u ev v f)

include r in
theorem commutes_times (j : OddIndex) :
    f.left ≫ times X j = times X j ≫ f.left := by
  apply detect u (f ≫ (𝟙 X)^j.n) (((𝟙 X)^j.n) ≫ f)
  intro z
  rw [← Category.assoc,← Category.assoc,r,comp_pow,comp_pow,Category.comp_id,
    Category.comp_id,← map_pow u,← map_pow u,← ofAdd_nsmul,← ofAdd_nsmul,r,map_nsmul (ev v)]

open Scheme.Modules
variable {L : X.left.Modules} {a : OddIndex}

def powerIso (r : realizes u ev v f) (i : (pullback f.left).obj L ≅ bundle L a)
    (j : OddIndex) :
    (pullback f.left).obj (bundle L j) ≅ bundle L (a*j) :=
  transitionIso L (commutes_times r j) ≪≫
    (transitionIso L (show times X j ≫ f.left = times X j ≫ f.left from rfl)).symm ≪≫
    (pullback (times X j)).mapIso i ≪≫
    transitionIso L ((times_mul j a).trans (by rw [_root_.mul_comm j a]))
end OddCohomology

end
end ACSP.Inversion.ProjectivePair.Cech

