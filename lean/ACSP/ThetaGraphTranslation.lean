import ACSP.CechGraphResolution

/-! # Translation on the common resolution

A commutative square on the sheaves gives an action on their common
resolution by applying the two lifts on the two summands. -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts
variable {X : Scheme.{0}} {R T : ShortComplex X.Modules} (a : R.X₁ ⟶ T.X₁)

set_option maxHeartbeats 800000

variable {t : X ⟶ X} (r : R ⟶ R.map (Scheme.Modules.pushforward t))
    (b : T ⟶ T.map (Scheme.Modules.pushforward t))
    (ha : r.τ₁ ≫ (Scheme.Modules.pushforward t).map a = a ≫ b.τ₁)

def graphMiddle :
    R.X₂ ⊞ T.X₂ ⟶ (Scheme.Modules.pushforward t).obj (R.X₂ ⊞ T.X₂) :=
  biprod.fst ≫ r.τ₂ ≫ (Scheme.Modules.pushforward t).map biprod.inl +
    biprod.snd ≫ b.τ₂ ≫ (Scheme.Modules.pushforward t).map biprod.inr

include ha in
theorem graph_square : r.τ₁ ≫ (Scheme.Modules.pushforward t).map (graphIn a) =
    graphIn a ≫ graphMiddle r b := by
  let H := Scheme.Modules.pushforward t
  change r.τ₁ ≫ H.map a = a ≫ b.τ₁ at ha
  have hr : r.τ₁ ≫ H.map R.f = R.f ≫ r.τ₂ := r.comm₁₂
  have hb : b.τ₁ ≫ H.map T.f = T.f ≫ b.τ₂ := b.comm₁₂
  change r.τ₁ ≫ H.map (graphIn a) = _
  rw [graphMiddle,Preadditive.comp_add,← Category.assoc _ biprod.fst,
    ← Category.assoc _ biprod.snd,graphIn,biprod.lift_fst,biprod.lift_snd,
    biprod.lift_eq,H.map_add,Preadditive.comp_add,H.map_comp,H.map_comp,H.map_comp,
    ← Category.assoc r.τ₁,hr,← Category.assoc r.τ₁,← Category.assoc r.τ₁,ha]
  simp only [Category.assoc,hb]
  rfl

def graphTranslate (a : R.X₁ ⟶ T.X₁) (r : R ⟶ R.map (Scheme.Modules.pushforward t))
    (b : T ⟶ T.map (Scheme.Modules.pushforward t))
    (ha : r.τ₁ ≫ (Scheme.Modules.pushforward t).map a = a ≫ b.τ₁) :
    graphResolution a ⟶ (graphResolution a).map (Scheme.Modules.pushforward t) := by
  let H := (graphResolution a).map (Scheme.Modules.pushforward t)
  have hz : graphIn a ≫ graphMiddle r b ≫ H.g = 0 := by
    rw [← Category.assoc,← graph_square a r b ha,Category.assoc]
    exact (congrArg (fun f => r.τ₁ ≫ f) H.zero).trans (comp_zero)
  exact ⟨r.τ₁,graphMiddle r b,cokernel.desc _ _ hz,graph_square a r b ha,
    (cokernel.π_desc _ _ hz).symm⟩

theorem graphMiddle_fst :
    graphMiddle r b ≫ (Scheme.Modules.pushforward t).map biprod.fst = biprod.fst ≫ r.τ₂ := by
  simp only [graphMiddle,Preadditive.add_comp,Category.assoc,← Functor.map_comp,
    biprod.inl_fst,biprod.inr_fst,Functor.map_zero,comp_zero,
    add_zero]
  erw [(Scheme.Modules.pushforward t).map_id,Category.comp_id]

theorem graphMiddle_snd :
    graphMiddle r b ≫ (Scheme.Modules.pushforward t).map biprod.snd = biprod.snd ≫ b.τ₂ := by
  simp only [graphMiddle,Preadditive.add_comp,Category.assoc,← Functor.map_comp,
    biprod.inl_snd,biprod.inr_snd,Functor.map_zero,comp_zero,
    zero_add]
  erw [(Scheme.Modules.pushforward t).map_id,Category.comp_id]

variable {k : Type} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}

theorem translatedQuotient_natural [Epi R.g] (over : t ≫ p = p) (m : R ⟶ T)
    (sq : r.τ₂ ≫ (Scheme.Modules.pushforward t).map m.τ₂ = m.τ₂ ≫ b.τ₂)
    (z : sectionQuotient p R) :
    quotientMap p m (translatedQuotient over r z) =
      translatedQuotient over b (quotientMap p m z) := by
  let H := Scheme.Modules.pushforward t
  have comm : r.τ₃ ≫ H.map m.τ₃ = m.τ₃ ≫ b.τ₃ := by
    have hr : r.τ₂ ≫ H.map R.g = R.g ≫ r.τ₃ := r.comm₂₃
    have hb : b.τ₂ ≫ H.map T.g = T.g ≫ b.τ₃ := b.comm₂₃
    apply (cancel_epi R.g).mp
    rw [← Category.assoc,← hr,Category.assoc,← H.map_comp,← m.comm₂₃,H.map_comp,
      ← Category.assoc,sq,Category.assoc,hb,← Category.assoc,m.comm₂₃,Category.assoc]
  obtain ⟨v,rfl⟩ := (onSections p R.g ⊤).range.mkQ_surjective z
  rw [translatedQuotient_mk]
  refine Eq.trans ?_ (translatedQuotient_mk over b (m.τ₃.app ⊤ v)).symm
  exact congrArg (fun f : R.X₃ ⟶ H.obj T.X₃ => (onSections p T.g ⊤).range.mkQ (f.app ⊤ v)) comm

end
end ACSP.Inversion.ProjectivePair.Cech

