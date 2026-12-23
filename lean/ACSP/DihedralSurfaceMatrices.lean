import ACSP.DihedralSurfaceAction

/-! # The two matrices on the pointed cohomology -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Scheme.Modules LocalFrameMap BundleChain FirstPull
noncomputable section
set_option maxHeartbeats 1900000
open MonObj
open CategoryTheory.Limits hiding pullback
variable {k : Type} [Field k] {X : Scheme.{0}}
    {E : Over (Spec (CommRingCat.of k))} [GrpObj E]
    {p : X ⟶ Spec (CommRingCat.of k)}
    {x : Spec (CommRingCat.of k) ⟶ X} {y : Spec (CommRingCat.of k) ⟶ (E ⨯ E).left}
    {d : (E ⨯ E).left ⟶ X} {f : X ⟶ X} {g : E ⨯ E ⟶ E ⨯ E}
    {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (P : PicardSystem X A) (Q : PicardSystem (E ⨯ E).left B)
    (rx : x ≫ p = 𝟙 _) (ry : y ≫ (E ⨯ E).hom = 𝟙 _)
    {a : A} {b : B} (h : y ≫ d = x)
    (i : (pullback d).obj (P.rep a) ≅ Q.rep b)
namespace PointRestriction
variable (sec : functions (E ⨯ E).left ⟶ Q.vanishing ry b)
    (hd : d ≫ p = (E ⨯ E).hom) (gen : spans Q ry sec)
    (res : Function.Bijective (induced hd (alongSection i)))
    (mul : Function.Bijective (coefficient (E ⨯ E).hom sec))
    (basis : k ≃ₗ[k] functionsSpace E) (full : Function.Surjective (twoPulls E))

def planeCoords : space p (P.vanishing rx a) ≃ₗ[k] (k × k) :=
  (compareSurface P Q rx ry h i sec hd gen res mul).trans (FirstPull.coordinates basis full).symm

variable [AlgebraicGeometry.IsIntegral (E ⨯ E).left] [UniversallyClosed (E ⨯ E).hom]
    (u : x ≫ f = x) (v : y ≫ g.left = y)
    (e : P.pullClass P f a = a) (sq : d ≫ f = g.left ≫ d) (hf : f ≫ p = p)

include v sq

theorem plane_action (T : (k × k) → (k × k))
    (act : ∀ z, pre g (FirstPull.coordinates basis full z) = FirstPull.coordinates basis full (T z)) :
    ∃ c : k, ∀ w, planeCoords P Q rx ry h i sec hd gen res mul basis full (induced hf (P.idealArrow rx u e) w) = c • T (planeCoords P Q rx ry h i sec hd gen res mul basis full w) := by
  obtain ⟨c,hc⟩ := compare_action P Q rx ry h i sec v hd gen res mul u e sq hf (Over.w g)
  refine ⟨c,fun w => ?_⟩
  apply (FirstPull.coordinates basis full).injective
  simp only [planeCoords,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply,
    hc]
  rw [LinearEquiv.map_smul,← act,LinearEquiv.apply_symm_apply]
  rfl

theorem plane_reflection (a₁ : g ≫ prod.fst = prod.fst)
    (a₂ : g ≫ prod.snd = (prod.snd : E ⨯ E ⟶ E)⁻¹) :
    ∃ c : k, ∀ w, planeCoords P Q rx ry h i sec hd gen res mul basis full (induced hf (P.idealArrow rx u e) w) =
      c • ((planeCoords P Q rx ry h i sec hd gen res mul basis full w).1,-(planeCoords P Q rx ry h i sec hd gen res mul basis full w).2) :=
  plane_action P Q rx ry h i sec hd gen res mul basis full u v e sq hf
    (fun z => (z.1,-z.2)) (pre_reflection basis full a₁ a₂)

theorem plane_shear (a₁ : g ≫ prod.fst = (prod.fst : E ⨯ E ⟶ E) * (prod.snd : E ⨯ E ⟶ E)^2)
    (a₂ : g ≫ prod.snd = prod.snd) :
    ∃ c : k, ∀ w, planeCoords P Q rx ry h i sec hd gen res mul basis full (induced hf (P.idealArrow rx u e) w) =
      c • ((planeCoords P Q rx ry h i sec hd gen res mul basis full w).1,(planeCoords P Q rx ry h i sec hd gen res mul basis full w).2 + 2*(planeCoords P Q rx ry h i sec hd gen res mul basis full w).1) :=
  plane_action P Q rx ry h i sec hd gen res mul basis full u v e sq hf
    (fun z => (z.1,z.2+2*z.1)) (pre_shear basis full a₁ a₂)

end PointRestriction
end
end ACSP.Inversion.ProjectivePair.Cech
