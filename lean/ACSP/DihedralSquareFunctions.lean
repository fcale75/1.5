import ACSP.DihedralFunctionCohomology

/-! # The two axes detect the two summands in degree one -/
namespace ACSP.Inversion.ProjectivePair.Cech.FirstPull
open AlgebraicGeometry CategoryTheory Scheme.Modules LocalFrameMap BundleChain MonObj
noncomputable section
set_option maxHeartbeats 1800000
variable {k : Type} [Field k] {X Y Z : Over (Spec (CommRingCat.of k))}
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
open CategoryTheory.Limits
variable {E : Over (Spec (CommRingCat.of k))} [GrpObj E]
local notation "π₁" => (prod.fst : E ⨯ E ⟶ E)
local notation "π₂" => (prod.snd : E ⨯ E ⟶ E)

def twoPulls (E : Over (Spec (CommRingCat.of k))) :
    (functionsSpace E × functionsSpace E) →ₗ[k] functionsSpace (E ⨯ E) :=
  LinearMap.coprod (pre (prod.fst : E ⨯ E ⟶ E)) (pre (prod.snd : E ⨯ E ⟶ E))

omit [GrpObj E] in
theorem twoPulls_apply (w : functionsSpace E × functionsSpace E) :
    twoPulls E w = pre π₁ w.1 + pre π₂ w.2 := rfl

theorem along_axes (w : functionsSpace E × functionsSpace E) :
    pre (prod.lift (𝟙 E) (1 : E ⟶ E)) (twoPulls E w) = w.1 ∧
    pre (prod.lift (1 : E ⟶ E) (𝟙 E)) (twoPulls E w) = w.2 := by
  rw [twoPulls_apply,map_add,← pre_comp,← pre_comp,prod.lift_fst,prod.lift_snd,
    pre_id,pre_one,add_zero,map_add,← pre_comp,← pre_comp,prod.lift_fst,prod.lift_snd,
    pre_one,pre_id,zero_add]
  exact ⟨rfl,rfl⟩

theorem twoPulls_injective : Function.Injective (twoPulls E) := by
  intro u v h
  have a := along_axes u
  rw [h] at a
  exact Prod.ext (a.1.symm.trans (along_axes v).1) (a.2.symm.trans (along_axes v).2)

variable (full : Function.Surjective (twoPulls E))
include full

theorem primitive (w : functionsSpace E) :
    pre (π₁ * π₂) w = pre π₁ w + pre π₂ w := by
  obtain ⟨v,hv⟩ := full (pre (π₁ * π₂) w)
  have a := along_axes v
  rw [hv,← pre_comp,← pre_comp,comp_mul,comp_mul,prod.lift_fst,prod.lift_snd,
    prod.lift_fst,prod.lift_snd,_root_.one_mul,_root_.mul_one,pre_id] at a
  rw [← hv,twoPulls_apply,← a.1,← a.2]

theorem pre_mul (u v : X ⟶ E) (w : functionsSpace E) :
    pre (u*v) w = pre u w + pre v w := by
  have t := congrArg (pre (prod.lift u v)) (primitive full w)
  rw [map_add,← pre_comp,← pre_comp,← pre_comp,comp_mul,prod.lift_fst,prod.lift_snd] at t
  exact t

end
end ACSP.Inversion.ProjectivePair.Cech.FirstPull
