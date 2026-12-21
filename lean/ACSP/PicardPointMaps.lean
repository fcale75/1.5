import ACSP.PicardFamilyDescent
import ACSP.PicardCurveTests
import ACSP.OddMultiplicationCover

/-! # Maps realized by morphisms of schemes form an additive subgroup -/
namespace ACSP.Inversion.ProjectivePair.Cech.PicardSystem
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj LocalFrameMap OddCohomology
noncomputable section
variable {k G A B Y : Type} [Field k] [AddCommGroup G] [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup Y] {X E : Over (Spec (CommRingCat.of k))} [GrpObj X]
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
set_option maxHeartbeats 2200000
attribute [local instance] PicardProducts.c PicardProducts.a
variable [GrpObj E]
    (v : Multiplicative G ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X))
    (u : Multiplicative Y ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ E))

def pointMaps : AddSubgroup (G → Y) where
  carrier := {φ | ∃ f : X ⟶ E, ∀ x : G, v (.ofAdd x) ≫ f = u (.ofAdd (φ x))}
  zero_mem' := ⟨1,fun x => by rw [comp_one,Pi.zero_apply,ofAdd_zero,map_one]⟩
  add_mem' := by
    rintro a b ⟨f,ha⟩ ⟨g,hb⟩
    exact ⟨f*g,fun x => by rw [comp_mul,ha,hb,Pi.add_apply,ofAdd_add,map_mul]⟩
  neg_mem' := by
    rintro a ⟨f,ha⟩
    exact ⟨f⁻¹,fun x => by rw [GrpObj.comp_inv,ha,Pi.neg_apply,ofAdd_neg,map_inv]⟩

open HamiltonCurve
open scoped Classical Quaternion
variable [CharP k 2]
    {c : Multiplicative (Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ E)}
    {R : PicardSystem E.left B} (O : OriginClass c R) (w : Omega k)

theorem OriginClass.act_on_map (left : O.realizes w.left.endomorphism)
    (right : O.realizes w.right.endomorphism) {a : G → Points k}
    (h : a ∈ pointMaps v c) (g : ℍ[ℤ]) :
    (fun x => w.integral g (a x)) ∈ pointMaps v c := by
  have tests (r : AddMonoid.End (Points k)) (h₁ : O.realizes r) :
      (fun x => r (a x)) ∈ pointMaps v c := by
    obtain ⟨f,hf⟩ := h
    obtain ⟨j,_,hj⟩ := h₁
    exact ⟨f ≫ j,fun x => by rw [← Category.assoc,hf,hj]⟩
  let M := pointMaps v c
  have total := M.add_mem (M.add_mem (M.add_mem (M.zsmul_mem h g.re)
    (M.zsmul_mem (tests _ left) g.imI)) (M.zsmul_mem (tests _ right) g.imJ))
    (M.zsmul_mem (tests _ (O.realizes_mul left right)) g.imK)
  convert total using 1
  funext x
  rw [Omega.integral,Trace.lift,Trace.sum]
  change (g.re : AddMonoid.End (Points k)) (a x) +
    (g.imI : AddMonoid.End (Points k)) (w.basis.i (a x)) +
    (g.imJ : AddMonoid.End (Points k)) (w.basis.j (a x)) +
    (g.imK : AddMonoid.End (Points k)) (w.basis.k (a x)) = _
  simp only [AddMonoid.End.intCast_apply,Pi.add_apply,Pi.smul_apply]
  rfl

end
end ACSP.Inversion.ProjectivePair.Cech.PicardSystem
