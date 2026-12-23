import ACSP.DihedralFirstFunctor
import ACSP.DihedralMatrixSpaces

/-! # Evaluation at a rational point on the two cohomology spaces -/
namespace ACSP.Inversion.ProjectivePair.Cech.PicardSystem
open AlgebraicGeometry CategoryTheory Scheme.Modules LocalFrameMap
noncomputable section
set_option maxHeartbeats 1500000
variable {k C : Type} [Field k] [AddCommGroup C] {X : Scheme.{0}}
    {p : X ⟶ Spec (CommRingCat.of k)} {z : Spec (CommRingCat.of k) ⟶ X}
    (Q : PicardSystem X C) (rat : z ≫ p = 𝟙 _)
    {a b c : C} {f g h : X ⟶ X}
open FirstPull

def evalSections (a : C) : Sections p (Q.rep a) ⊤ →ₗ[k] k :=
  (Q.atPoint rat).symm.toLinearMap.comp (onSections p (Q.evaluate rat a) ⊤)

def atBoundary (a : C) : k →ₗ[k] space p (Q.vanishing rat a) :=
  (connecting p (PointImage.short (Q.evaluate rat a))).comp (Q.atPoint rat).toLinearMap

def forgetPoint (a : C) : space p (Q.vanishing rat a) →ₗ[k] space p (Q.rep a) :=
  coefficient p (Q.includeVanishing rat a)

theorem exact_value (a : C) :
    (Q.atBoundary rat a).ker = (Q.evalSections rat a).range := by
  ext s
  rw [LinearMap.mem_ker,LinearMap.mem_range,atBoundary,LinearMap.comp_apply,connecting_zero]
  exact exists_congr fun x => ((Q.atPoint rat).symm_apply_eq).symm

theorem exact_forget (a : C) :
    (Q.forgetPoint rat a).ker = (Q.atBoundary rat a).range := by
  ext x
  rw [LinearMap.mem_ker,LinearMap.mem_range]
  refine (coefficient_zero (PointImage.short (Q.evaluate rat a)) x).trans ?_
  constructor
  · rintro ⟨v,hv⟩
    obtain ⟨s,rfl⟩ := (Q.atPoint rat).surjective v
    exact ⟨s,hv⟩
  · rintro ⟨s,hs⟩
    exact ⟨Q.atPoint rat s,hs⟩

theorem forget_onto (a : C) : Function.Surjective (Q.forgetPoint rat a) := by
  let S := PointImage.sequence (Q.evaluate rat a)
  have h : TopCat.Presheaf.IsFlasque S.X₃.presheaf := PointImage.flasque z (Q.fiberZero z)
  have e : S.ShortExact := PointImage.short _
  have surj := @coefficient_onto k _ X S p e h
  exact surj

end
end ACSP.Inversion.ProjectivePair.Cech.PicardSystem
