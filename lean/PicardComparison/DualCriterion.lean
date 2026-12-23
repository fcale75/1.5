import UniformTwist
import BoundedPowers
import DoubleClass
import MultipleRow

/-! # The geometric points of the dual are the translation-invariant classes

The powers with exponents 2^i belong to a single finite type family.
Two therefore lie in the same connected component, so a positive multiple
is algebraically trivial. Divisibility of the dual and the theorem on
torsion line bundles remove the multiple.
-/
namespace ACSP.PicardDual
open AlgebraicGeometry CategoryTheory MonObj
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Moduli
open OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore
open ACSP.Polarization Inversion.ProjectivePair.Cech LocalFrameMap
noncomputable section
set_option maxHeartbeats 2000000
attribute [local implicit_reducible] AGp.over
variable {k : Type} [Field k] {A D : AGp (Sp k)}
    {p : AGp.Bi A D}
local notation "pt" => Over.mk (𝟙 (Sp k))
open AGp OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods



theorem criterion [IsAlgClosed k] [DualExistence] (h : IsDual A D p) :
    pointCriterion h.rep := by
  intro q
  constructor
  · rintro ⟨y,rfl⟩ t
    change (rightTranslate t).left.picMap ((atPt A.alg y.toMul).picMap p) =
      (atPt A.alg y.toMul).picMap p
    rw [atPoint p y.toMul]
    exact row_fixed h.bi_core _ t
  · intro inv
    obtain ⟨L,rfl⟩ := A.alg.X.pic_surjective q
    have := h.left.proper
    have := h.left.smooth
    have := h.left.projective
    obtain ⟨H,ha,e⟩ := symmetric_ample h
    obtain ⟨_,_,_⟩ := h.left.mul_k 2 (by decide)
    obtain ⟨K,g⟩ := both_generated ((2:ℕ) • 𝟙 A).alg.hom (ha.polarized A.alg.π)
      e (twice_fixed h _ inv)
    obtain ⟨n,hn,t⟩ := multiple_trivial A.alg L K g
    exact of_multiple h _ hn t

end
end ACSP.PicardDual
#print axioms ACSP.PicardDual.criterion
