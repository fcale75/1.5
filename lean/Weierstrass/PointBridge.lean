import GroupBridge
import ChartBridge

/-! # Compatibility between the group of sections and the affine point law -/
open AlgebraicGeometry CategoryTheory NeronModelInfra WeierstrassProjModel
  WeierstrassCurve.DrinfeldGlobal ACSP.Inversion.ProjectivePair.Cech
open scoped Classical CategoryTheory.MonObj
namespace ACSP.WeierstrassBridge
noncomputable section
set_option maxHeartbeats 3600000
variable {k : Type} [Field k] (W : WeierstrassCurve k)
local notation "V" => W.toProjective
local notation "B" => Spec (CommRingCat.of k)
local notation "π₀" => projModelStrCR V
local notation "A" => W.toAffine.CoordinateRing

theorem eval_chart [W.IsElliptic] (G : RelativeGroupLaw k π₀)
    (t : B ⟶ B) (ht : t = 𝟙 B)
    (ev : SchemeHomOver t π₀ ≃ W.toAffine.Point)
    (mul : ∀ p q, ev (G.mul t p q) = ev p + ev q)
    (eval : ∀ (p : SchemeHomOver t π₀) (χ : ZChartRing V →+* k),
      p.1 = Spec.map (CommRingCat.ofHom χ) ≫ zChartι V →
        ∃ h, ev p = WeierstrassCurve.Affine.Point.some (χ (xOverZ V)) (χ (yOverZ V)) h) :
    letI := groupScheme G
    ∃ (u : Multiplicative W.toAffine.Point ≃* (Over.mk (𝟙 B) ⟶ Over.mk π₀))
      (j : Spec (CommRingCat.of A) ⟶ projModelCR V) (_ : IsOpenImmersion j),
      j ≫ π₀ = Spec.map (CommRingCat.ofHom (affineScalars W)) ∧
      ∀ x y h, Spec.map (CommRingCat.ofHom (affineEvaluation W h)) ≫ j =
        (u (.ofAdd (.some x y h))).left := by
  let := groupScheme G
  subst t
  let v : (Over.mk (𝟙 B) ⟶ Over.mk π₀) ≃* Multiplicative W.toAffine.Point :=
    { toEquiv := ((pointEquiv _).trans ev).trans Multiplicative.ofAdd
      map_mul' := by
        intro a b
        change Multiplicative.ofAdd (ev (point (a*b))) =
          Multiplicative.ofAdd (ev (point a) + ev (point b))
        rw [point_mul,mul] }
  obtain ⟨j,imm,base,formula⟩ := affine_chart W
  refine ⟨v.symm,j,imm,base,fun x y h => ?_⟩
  obtain ⟨χ,eq,hx,hy⟩ := formula x y h
  let p := Spec.map (CommRingCat.ofHom (affineEvaluation W h)) ≫ j
  have comp : p ≫ π₀ = 𝟙 B := by
    unfold p
    rw [Category.assoc,base,← Spec.map_comp,← CommRingCat.ofHom_comp]
    have e : (affineEvaluation W h).comp (affineScalars W) = RingHom.id k := by
      ext a
      change affineEvaluation W h (AdjoinRoot.mk W.toAffine.polynomial
        (Polynomial.C (Polynomial.C a))) = a
      refine (AdjoinRoot.evalEval_mk (p := W.toAffine.polynomial) (x := x) (y := y) h.1
        (Polynomial.C (Polynomial.C a))).trans ?_
      rw [Polynomial.evalEval_C,Polynomial.eval_C]
    rw [e]
    exact Spec.map_id _
  let a : Over.mk (𝟙 B) ⟶ Over.mk π₀ := Over.homMk p comp
  suffices a = v.symm (.ofAdd (.some x y h)) from congrArg Over.Hom.left this
  apply v.injective
  rw [v.apply_symm_apply]
  change Multiplicative.ofAdd (ev (point a)) = _
  obtain ⟨h',val⟩ := eval (point a) χ eq
  rw [val]
  subst x y
  rfl

end
end ACSP.WeierstrassBridge
