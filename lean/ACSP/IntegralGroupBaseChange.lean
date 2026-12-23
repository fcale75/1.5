import ACSP.IntegralFieldChart
import Mathlib.AlgebraicGeometry.Geometrically.Integral

/-! # Geometric integrality of an integral group over an algebraically closed field

For a pair of points in the base change, take a common affine open for
their images. Its inverse image is integral and contains both points.
-/
namespace ACSP.CurveDegree
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
open scoped Classical TensorProduct
variable {k : Type} [Field k] [IsAlgClosed k]
set_option maxHeartbeats 2400000

open Inversion.ProjectivePair
variable {E : Over (Spec (CommRingCat.of k))} [GrpObj E] [LocallyOfFiniteType E.hom]
    [AlgebraicGeometry.IsIntegral E.left] {K : Type} [Field K]
local notation "S" => Spec (CommRingCat.of k)

theorem field_irreducible (g : Spec (CommRingCat.of K) ⟶ S) :
    IrreducibleSpace (pullback E.hom g : Scheme) := by
  refine { toNonempty := inferInstance, isPreirreducible_univ := ?_ }
  rintro u v hu hv ⟨x,_,hx⟩ ⟨y,_,hy⟩
  let p := pullback.fst E.hom g
  obtain ⟨W,hw,ax,ay⟩ := group_commonAffine (X := E) (p x) (p y)
  have : IsAffine W.toScheme := hw
  have : Nonempty W.toScheme := ⟨⟨p x,ax⟩⟩
  have : AlgebraicGeometry.IsIntegral W.toScheme := isIntegral_of_isOpenImmersion W.ι
  have := integral_affine (W.ι ≫ E.hom) g
  let e := pullbackRightPullbackFstIso E.hom g W.ι
  have : AlgebraicGeometry.IsIntegral (pullback W.ι p) :=
    AlgebraicGeometry.IsIntegral.of_isIso e.inv
  let j := pullback.snd W.ι p
  have range : Set.range j = p ⁻¹' (W : Set E.left) := by
    unfold j
    rw [IsOpenImmersion.range_pullbackSnd,Scheme.Opens.opensRange_ι]
    rfl
  obtain ⟨a,ha⟩ := (show x ∈ Set.range j by rw [range]; exact ax)
  obtain ⟨b,hb⟩ := (show y ∈ Set.range j by rw [range]; exact ay)
  obtain ⟨z,hz,hz'⟩ := nonempty_preirreducible_inter
    (hu.preimage j.continuous) (hv.preimage j.continuous)
    ⟨a,show j a ∈ u by rwa [ha]⟩ ⟨b,show j b ∈ v by rwa [hb]⟩
  exact ⟨j z,trivial,hz,hz'⟩

theorem group_integral [CharP k 2] : GeometricallyIntegral E.hom := by
  constructor
  intro L _ g Z p q h
  have := field_irreducible (E := E) g
  have := Inversion.SquareZero.reduced_product E.hom g
  have := isIntegral_of_irreducibleSpace_of_isReduced (pullback E.hom g)
  exact AlgebraicGeometry.IsIntegral.of_isIso h.isoPullback.inv

end
end ACSP.CurveDegree
