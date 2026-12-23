import DualFibre
import DualDimension
import DualPoints
import ACSP.DualVarietyPoints

/-! # A represented dual of the right dimension gives the required closed dual
once its points have been identified. -/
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
    {p : Lines A.alg (over D.alg)}
local notation "pt" => Over.mk (𝟙 (Sp k))

def pointCriterion (r : RepresentsZero A.alg A.zeroHom D p) : Prop :=
  ∀ q : A.alg.X.Pic, q ∈ (fibreHom r).range ↔ ∀ t : pt ⟶ A.over,
    (rightTranslate t).left.picMap q = q

theorem from_component (a : A.AbVar) (d : D.AbVar) (dim : D.dim = A.dim)
    (r : RepresentsZero A.alg A.zeroHom D p) (img : pointCriterion r)
    (S : ModuliSpace A.alg)
    {B : Type} [AddCommGroup B] (P : PicardSystem A.alg.X B) (T : PicardProducts A.over) :
    Nonempty (DualVariety P T) := by
  let W := Additive (pt ⟶ D.over)
  let e : Multiplicative W ≃* (pt ⟶ D.over) := MulEquiv.refl _
  let v : W →+ B := P.readPic.toAddMonoidHom.comp (fibreHom r)
  have := d.proper
  refine ⟨{
    B := D.over
    proper := d.proper
    integral := integral d
    W := W
    points := e
    incl := v
    inj := P.readPic.injective.comp (eval_injective r)
    image := ?_
    closed := ?_
    dimension := dimension a d dim }⟩
  · intro b
    obtain ⟨q,rfl⟩ := P.readPic.surjective b
    have eq : P.readPic q ∈ v.range ↔ q ∈ (fibreHom r).range := by
      constructor
      · rintro ⟨w,h⟩
        exact ⟨w,P.readPic.injective h⟩
      · rintro ⟨w,rfl⟩
        exact ⟨w,rfl⟩
    rw [eq,img q]
    apply forall_congr'
    intro t
    rw [← P.readPic_pull, P.readPic.injective.eq_iff]
  · obtain ⟨j,hj,fib⟩ := in_universal S r T.universal P
    exact ⟨j,hj,fun w => fib w.toMul⟩

end
end ACSP.PicardDual
#print axioms ACSP.PicardDual.from_component
