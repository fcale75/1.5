import ACSP.AffineOpenCoordinates
import ACSP.CubicSecondChart

/-! # An affine Weierstrass immersion suffices for both charts

Any rational point in the image corresponds to evaluation at a
solution of the affine equation. In particular the identity cannot
belong to the image if the labelling of points is injective. -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace
open ACSP.Arithmetic.HamiltonSplit LocalFrameMap RationalValue
noncomputable section
variable {k : Type} [Field k] [CharP k 2] {X : Scheme.{0}} {U : X.Opens}
    {p : X ⟶ Spec (CommRingCat.of k)}
    {c : HamiltonCurve.Points k → (Spec (CommRingCat.of k) ⟶ X)}
set_option maxHeartbeats 1800000

open scoped Classical
open HamiltonCurve

namespace CubicAffine

theorem eval_point (v : Pole.R k →+* k) (sc : ∀ b, v (Pole.scalar k b) = b) :
    ∃ x y, ∃ h : (E k).toAffine.Nonsingular x y, v = Pole.value h := by
  let x := v (Pole.xx k)
  let y := v (Pole.yy k)
  have h : (E k).toAffine.Nonsingular x y := by
    rw [← WeierstrassCurve.Affine.equation_iff_nonsingular,equation]
    simpa only [map_add,map_pow] using congrArg v (Pole.curve_eq k)
  refine ⟨x,y,h,?_⟩
  have eq : v.comp (Pole.incl k) = (Pole.value h).comp (Pole.incl k) := by
    apply Polynomial.ringHom_ext
    · intro b
      exact (sc b).trans (Pole.value_scalar h b).symm
    · exact (Pole.value_x h).symm
  apply RingHom.ext
  intro g
  obtain ⟨A,B,rfl⟩ := Pole.represent g
  rw [Pole.expr,map_add,map_mul,map_add,map_mul,Pole.value_y]
  exact congrArg₂ (· + ·) (DFunLike.congr_fun eq A)
    (congrArg (y * ·) (DFunLike.congr_fun eq B))

variable (j : Spec (CommRingCat.of (Pole.R k)) ⟶ X) [IsOpenImmersion j]
    (over : j ≫ p = Spec.map (CommRingCat.ofHom (Pole.scalar k)))
    (pts : ∀ x y h, Spec.map (CommRingCat.ofHom (Pole.value h)) ≫ j = c (.some x y h))

include over pts in
theorem off_image (rat : c 0 ≫ p = 𝟙 _) (inj : Function.Injective c) :
    origin (c 0) ∉ j ''ᵁ ⊤ := by
  rw [Scheme.Hom.image_top_eq_opensRange]
  intro mem
  have sub : Set.range (c 0) ⊆ Set.range j := by
    rintro _ ⟨z,rfl⟩
    rw [Subsingleton.elim z (IsLocalRing.closedPoint k)]
    exact mem
  let u := IsOpenImmersion.lift j (c 0) sub
  have fac : u ≫ j = c 0 := IsOpenImmersion.lift_fac _ _ _
  have eq : CommRingCat.ofHom (Pole.scalar k) ≫ Spec.preimage u = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp,Spec.map_preimage,Spec.map_id,← over,← Category.assoc,fac,rat]
  have sc (b : k) : (Spec.preimage u).hom (Pole.scalar k b) = b :=
    congrArg (fun f : CommRingCat.of k ⟶ CommRingCat.of k => f.hom b) eq
  obtain ⟨x,y,h,e⟩ := eval_point _ sc
  have he : CommRingCat.ofHom (Pole.value h) = Spec.preimage u :=
    congrArg CommRingCat.ofHom e.symm
  have t := pts x y h
  rw [he,Spec.map_preimage,fac] at t
  cases inj t

def ofImmersion (rat : c 0 ≫ p = 𝟙 _) (inj : Function.Injective c)
    (over : j ≫ p = Spec.map (CommRingCat.ofHom (Pole.scalar k)))
    (pts : ∀ x y h, Spec.map (CommRingCat.ofHom (Pole.value h)) ≫ j = c (.some x y h)) :
    CubicAffine p c :=
  ofRing (j ''ᵁ ⊤) (OpenCoordinates.affine j) (off_image j over pts rat inj)
    (fun x y h => OpenCoordinates.on j _ _ (pts x y h)) (OpenCoordinates.coord j).hom.hom
    (ConcreteCategory.bijective_of_isIso _).2 (OpenCoordinates.scalar j _ over)
    (fun x y h => OpenCoordinates.point j _ _ (pts x y h) _)

end CubicAffine
end
end ACSP.Inversion.ProjectivePair.Cech
