import ACSP.ThetaResolution

/-! # The action of a lift on the quotient of global sections -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
variable {Y : Scheme.{0}} {L : Y.Modules} {t : Y ⟶ Y}

set_option maxHeartbeats 800000

variable {k : Type} [Field k] {p q : Y ⟶ Spec (CommRingCat.of k)}
    {R : ShortComplex Y.Modules}

def changeStructureMap (e : q = p) (R : ShortComplex Y.Modules) :
    sectionQuotient q R ≃ₗ[k] sectionQuotient p R := by
  subst q
  exact LinearEquiv.refl _ _

theorem changeStructureMap_mk (e : q = p) (v : Γ(R.X₃,⊤)) :
    changeStructureMap e R ((onSections q R.g ⊤).range.mkQ v) =
      (onSections p R.g ⊤).range.mkQ v := by
  subst q
  rfl

def translatedQuotient (over : t ≫ p = p)
    (a : R ⟶ R.map (Scheme.Modules.pushforward t)) :
    sectionQuotient p R →ₗ[k] sectionQuotient p R :=
  (changeStructureMap over R).toLinearMap.comp
    ((pushQuotient p t R).toLinearMap.comp (quotientMap p a))

theorem translatedQuotient_mk (over : t ≫ p = p)
    (a : R ⟶ R.map (Scheme.Modules.pushforward t)) (v : Γ(R.X₃,⊤)) :
    translatedQuotient over a ((onSections p R.g ⊤).range.mkQ v) =
      (onSections p R.g ⊤).range.mkQ (a.τ₃.app ⊤ v) :=
  changeStructureMap_mk (R := R) over (a.τ₃.app ⊤ v)

theorem translatedQuotient_independent (over : t ≫ p = p)
    (a b : resolutionOne L ⟶ (resolutionOne L).map (Scheme.Modules.pushforward t))
    (h : a.τ₁ = b.τ₁) : translatedQuotient over a = translatedQuotient over b := by
  unfold translatedQuotient
  rw [extension_independent p a b h]

variable {X : Scheme.{0}} {π : Y ⟶ X} (over : t ≫ π = π)

theorem lift_square {M N : Y.Modules}
    {α : M ⟶ (Scheme.Modules.pushforward t).obj M}
    {β : N ⟶ (Scheme.Modules.pushforward t).obj N}
    (f : M ⟶ N) (sq : α ≫ (Scheme.Modules.pushforward t).map f = f ≫ β) :
    liftOnImage α over ≫ (Scheme.Modules.pushforward π).map f =
      (Scheme.Modules.pushforward π).map f ≫ liftOnImage β over := by
  let e := Scheme.Modules.pushforwardComp t π ≪≫ Scheme.Modules.pushforwardCongr over
  let H := Scheme.Modules.pushforward π
  change (H.map α ≫ e.hom.app M) ≫ H.map f = H.map f ≫ H.map β ≫ e.hom.app N
  rw [Category.assoc,← e.hom.naturality]
  change H.map α ≫ H.map ((Scheme.Modules.pushforward t).map f) ≫ e.hom.app N = _
  rw [← Category.assoc,← H.map_comp,sq,H.map_comp,Category.assoc]

def liftComplex (over : t ≫ π = π) (a : R ⟶ R.map (Scheme.Modules.pushforward t)) :
    R.map (Scheme.Modules.pushforward π) ⟶ R.map (Scheme.Modules.pushforward π) where
  τ₁ := liftOnImage a.τ₁ over
  τ₂ := liftOnImage a.τ₂ over
  τ₃ := liftOnImage a.τ₃ over
  comm₁₂ := lift_square over R.f a.comm₁₂
  comm₂₃ := lift_square over R.g a.comm₂₃

theorem lift_global (α : L ⟶ (Scheme.Modules.pushforward t).obj L) (v : Γ(L,⊤)) :
    (liftOnImage α over).app ⊤ v = α.app ⊤ v := by
  change L.presheaf.map (𝟙 (Opposite.op ⊤)) (α.app ⊤ v) = α.app ⊤ v
  rw [L.presheaf.map_id]
  rfl

variable (r : X ⟶ Spec (CommRingCat.of k))

theorem translate_pushQuotient (a : R ⟶ R.map (Scheme.Modules.pushforward t))
    (z : sectionQuotient r (R.map (Scheme.Modules.pushforward π))) :
    pushQuotient r π R (quotientMap r (liftComplex over a) z) =
      translatedQuotient (show t ≫ π ≫ r = π ≫ r by rw [← Category.assoc,over]) a
        (pushQuotient r π R z) := by
  obtain ⟨v,rfl⟩ := (onSections r (R.map (Scheme.Modules.pushforward π)).g ⊤).range.mkQ_surjective z
  exact (congrArg (onSections (π ≫ r) R.g ⊤).range.mkQ (lift_global over a.τ₃ v)).trans
    (translatedQuotient_mk (R := R) (show t ≫ π ≫ r = π ≫ r by rw [← Category.assoc,over])
      a v).symm

end
end ACSP.Inversion.ProjectivePair.Cech

