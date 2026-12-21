import ACSP.ThetaGraphNaturality

/-! # Pushing a translated line bundle through a commutative square -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
variable {X Y : Scheme.{0}} {t : X ⟶ X} {u : Y ⟶ Y} {f : Y ⟶ X}
    (square : u ≫ f = f ≫ t) {N : Y.Modules} {R : ShortComplex Y.Modules}

set_option maxHeartbeats 800000

def exchangePush (square : u ≫ f = f ≫ t) :
    Scheme.Modules.pushforward u ⋙ Scheme.Modules.pushforward f ≅
      Scheme.Modules.pushforward f ⋙ Scheme.Modules.pushforward t :=
  Scheme.Modules.pushforwardComp u f ≪≫ Scheme.Modules.pushforwardCongr square ≪≫
    (Scheme.Modules.pushforwardComp f t).symm

def pushLift (square : u ≫ f = f ≫ t) (β : N ⟶ (Scheme.Modules.pushforward u).obj N) :
    (Scheme.Modules.pushforward f).obj N ⟶
      (Scheme.Modules.pushforward t).obj ((Scheme.Modules.pushforward f).obj N) :=
  (Scheme.Modules.pushforward f).map β ≫ (exchangePush square).hom.app N

theorem pushLift_natural {M : Y.Modules} {α : M ⟶ (Scheme.Modules.pushforward u).obj M}
    {β : N ⟶ (Scheme.Modules.pushforward u).obj N}
    (d : M ⟶ N) (h : α ≫ (Scheme.Modules.pushforward u).map d = d ≫ β) :
    pushLift square α ≫ (Scheme.Modules.pushforward t).map
      ((Scheme.Modules.pushforward f).map d) =
    (Scheme.Modules.pushforward f).map d ≫ pushLift square β := by
  let H := Scheme.Modules.pushforward f
  let e := exchangePush square
  change (H.map α ≫ e.hom.app M) ≫
    (Scheme.Modules.pushforward f ⋙ Scheme.Modules.pushforward t).map d =
      H.map d ≫ H.map β ≫ e.hom.app N
  rw [Category.assoc,← e.hom.naturality]
  change H.map α ≫ H.map ((Scheme.Modules.pushforward u).map d) ≫ e.hom.app N = _
  rw [← Category.assoc,← H.map_comp,h,H.map_comp,Category.assoc]

def pushLiftComplex (square : u ≫ f = f ≫ t) (a : R ⟶ R.map (Scheme.Modules.pushforward u)) :
    R.map (Scheme.Modules.pushforward f) ⟶
      (R.map (Scheme.Modules.pushforward f)).map (Scheme.Modules.pushforward t) where
  τ₁ := pushLift square a.τ₁
  τ₂ := pushLift square a.τ₂
  τ₃ := pushLift square a.τ₃
  comm₁₂ := pushLift_natural square R.f a.comm₁₂
  comm₂₃ := pushLift_natural square R.g a.comm₂₃

theorem pushLift_global (β : N ⟶ (Scheme.Modules.pushforward u).obj N) (v : Γ(N,⊤)) :
    (pushLift square β).app ⊤ v = β.app ⊤ v := by
  change N.presheaf.map (𝟙 (Opposite.op ⊤)) (β.app ⊤ v) = β.app ⊤ v
  rw [N.presheaf.map_id]
  rfl

variable {k : Type} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}

theorem pushLift_quotient (a : R ⟶ R.map (Scheme.Modules.pushforward u))
    (ht : t ≫ p = p) (hu : u ≫ f ≫ p = f ≫ p)
    (z : sectionQuotient p (R.map (Scheme.Modules.pushforward f))) :
    pushQuotient p f R (translatedQuotient ht (pushLiftComplex square a) z) =
      translatedQuotient hu a (pushQuotient p f R z) := by
  obtain ⟨v,rfl⟩ := (onSections p (R.map (Scheme.Modules.pushforward f)).g ⊤).range.mkQ_surjective z
  rw [translatedQuotient_mk]
  exact (congrArg (onSections (f ≫ p) R.g ⊤).range.mkQ (pushLift_global square a.τ₃ v)).trans
    (translatedQuotient_mk hu a v).symm

end
end ACSP.Inversion.ProjectivePair.Cech

