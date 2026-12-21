import ACSP.DeckKernel
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

/-! # The kernel on rational points is finite -/
namespace ACSP.Inversion.ProjectivePair.Cech.LocalFrameMap
open AlgebraicGeometry CategoryTheory MonObj
noncomputable section

variable {k : Type} [Field k] [IsAlgClosed k]
    {X Y : Over (Spec (CommRingCat.of k))} [GrpObj X] [GrpObj Y]
    (f : Y ⟶ X) [IsMonHom f] [IsFinite f.left] [LocallyOfFiniteType X.hom]
    {A : Type} [AddCommGroup A]

local notation "S" => Spec (CommRingCat.of k)
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))

theorem finite_point_kernel : Finite (onPoints f).ker := by
  have ft : LocallyOfFiniteType Y.hom := by
    rw [← Over.w f]
    infer_instance
  let t : S := IsLocalRing.closedPoint k
  let z := (1 : pt ⟶ X).left t
  let W := f.left ⁻¹' {z}
  have : Finite W := Set.finite_coe_iff.mpr (f.left.finite_preimage_singleton z)
  let e : (onPoints f).ker → W := fun x => ⟨x.val.left t, by
    have h : x.val ≫ f = 1 := x.property
    exact congrArg (fun y : pt ⟶ X => y.left t) h⟩
  refine Finite.of_injective e ?_
  intro a b h
  apply Subtype.ext
  ext1
  exact ext_of_apply_closedPoint_eq Y.hom (Over.w _) (Over.w _) (congrArg Subtype.val h)

variable (u : Multiplicative A ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Y))

def pointKernel : AddSubgroup A where
  carrier := {a | onPoints f (u (.ofAdd a)) = 1}
  zero_mem' := by
    change onPoints f (u 1) = 1
    rw [map_one,map_one]
  add_mem' := by
    intro a b ha hb
    change onPoints f (u (Multiplicative.ofAdd a * .ofAdd b)) = 1
    rw [map_mul,map_mul,show onPoints f (u (.ofAdd a)) = 1 from ha,
      show onPoints f (u (.ofAdd b)) = 1 from hb,_root_.one_mul]
  neg_mem' := by
    intro a ha
    change onPoints f (u (Multiplicative.ofAdd a)⁻¹) = 1
    rw [map_inv,map_inv,show onPoints f (u (.ofAdd a)) = 1 from ha,inv_one]

def pointInclusion : Multiplicative (pointKernel f u) →* (pt ⟶ Y) :=
  u.toMonoidHom.comp (AddMonoidHom.toMultiplicative (pointKernel f u).subtype)

omit [IsFinite f.left] [LocallyOfFiniteType X.hom] [IsAlgClosed k] in
theorem pointInclusion_range : (pointInclusion f u).range = (onPoints f).ker := by
  ext x
  constructor
  · rintro ⟨g,rfl⟩
    exact g.toAdd.property
  · intro hx
    have mem : (u.symm x).toAdd ∈ pointKernel f u := by
      change onPoints f (u (u.symm x)) = 1
      rw [u.apply_symm_apply]
      exact hx
    exact ⟨.ofAdd ⟨_,mem⟩,u.apply_symm_apply x⟩

theorem finite_pointKernel : Finite (Multiplicative (pointKernel f u)) := by
  have := finite_point_kernel f
  refine Finite.of_injective (fun g : Multiplicative (pointKernel f u) =>
    (⟨pointInclusion f u g,g.toAdd.property⟩ : (onPoints f).ker)) ?_
  intro g h e
  apply Multiplicative.toAdd.injective
  apply Subtype.ext
  apply Multiplicative.ofAdd.injective
  apply u.injective
  exact congrArg Subtype.val e

end
end ACSP.Inversion.ProjectivePair.Cech.LocalFrameMap
