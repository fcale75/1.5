import ACSP.DeckAffineRings

/-! # A covering by translation graphs detects functions on the fiber product -/
namespace ACSP.Inversion.ProjectivePair.Cech.LocalFrameMap
open AlgebraicGeometry CategoryTheory
open Scheme.Modules
noncomputable section
variable {X Y : Scheme.{0}} {f : Y ⟶ X} {t u : Y ⟶ Y} {M : X.Modules}

variable {Z : Scheme.{0}} {G : Type}

theorem open_cover_injective (i : G → (Y ⟶ Z)) [∀ g, IsOpenImmersion (i g)]
    (cover : ∀ z : Z, ∃ g y, i g y = z)
    {W : Z.Opens} {V : Y.Opens} (eq : ∀ g, V = (i g) ⁻¹ᵁ W) :
    Function.Injective (fun c : Γ(Z,W) => fun g => (i g).appLE W V (eq g).le c) := by
  intro a b h
  apply Z.IsSheaf.section_ext
  intro z hz
  obtain ⟨g,y,rfl⟩ := cover z
  have e := congrFun h g
  change (i g).appLE W V (eq g).le a = (i g).appLE W V (eq g).le b at e
  have same : (i g).app W a = (i g).app W b := by
    have v := eq g
    subst V
    rwa [Scheme.Hom.appLE_eq_app] at e
  refine ⟨(i g) ''ᵁ ((i g) ⁻¹ᵁ W),Set.image_preimage_subset _ _,⟨y,hz,rfl⟩,?_⟩
  have test := congrArg (((i g).appIso ((i g) ⁻¹ᵁ W)).inv) same
  rw [← CommRingCat.comp_apply,← CommRingCat.comp_apply,Scheme.Hom.app_appIso_inv] at test
  exact test

variable {p q : Z ⟶ Y} {i : Y ⟶ Z} {V : Y.Opens}

theorem graph_preimage (l : i ≫ p = 𝟙 Y) (r : i ≫ q = t) (stable : V ≤ t ⁻¹ᵁ V) :
    V = i ⁻¹ᵁ (p ⁻¹ᵁ V ⊓ q ⁻¹ᵁ V) := by
  change V = (i ≫ p) ⁻¹ᵁ V ⊓ (i ≫ q) ⁻¹ᵁ V
  rw [l,r]
  exact (inf_eq_left.mpr stable).symm

theorem graph_left (l : i ≫ p = 𝟙 Y) {W : Z.Opens} (a : W ≤ p ⁻¹ᵁ V) (b : V ≤ i ⁻¹ᵁ W) :
    p.appLE V W a ≫ i.appLE W V b = 𝟙 _ := by
  rw [Scheme.Hom.appLE_comp_appLE]
  simp only [l]
  exact (Scheme.Hom.app_eq_appLE (𝟙 Y) (U := V)).symm.trans (Scheme.Hom.id_app V)

theorem graph_right (r : i ≫ q = t) {W : Z.Opens} (a : W ≤ q ⁻¹ᵁ V) (b : V ≤ i ⁻¹ᵁ W)
    (stable : V ≤ t ⁻¹ᵁ V) :
    q.appLE V W a ≫ i.appLE W V b = t.appLE V V stable := by
  rw [Scheme.Hom.appLE_comp_appLE]
  simp only [r]

open TensorProduct

theorem graphs_detect [IsAffineHom f] (sq : IsPullback p q f f)
    (d : G → (Y ⟶ Y)) (over : ∀ g, d g ≫ f = f)
    (i : G → (Y ⟶ Z)) [∀ g, IsOpenImmersion (i g)]
    (first : ∀ g, i g ≫ p = 𝟙 Y) (second : ∀ g, i g ≫ q = d g)
    (cover : ∀ z : Z, ∃ g y, i g y = z)
    {U : X.Opens} (a : IsAffineOpen U) :
    let _ := (f.app U).hom.toAlgebra
    let S := Γ(Y,f ⁻¹ᵁ U)
    ∃ e : S ⊗[Γ(X,U)] S → G → S, Function.Injective e ∧
      ∀ x y g, e (x ⊗ₜ[Γ(X,U)] y) g = x * deckRing (over g) U y := by
  let _ := (f.app U).hom.toAlgebra
  let V := f ⁻¹ᵁ U
  let W := p ⁻¹ᵁ V ⊓ q ⁻¹ᵁ V
  have eq (g : G) : V = (i g) ⁻¹ᵁ W :=
    graph_preimage (first g) (second g) (deck_open (over g) U)
  obtain ⟨e,inj,prod⟩ := tensor_square (affine_square sq a)
  refine ⟨_,(open_cover_injective i cover eq).comp inj,?_⟩
  intro x y g
  change (i g).appLE W V (eq g).le (e (x ⊗ₜ[Γ(X,U)] y)) = _
  rw [prod,map_mul,← CommRingCat.comp_apply,← CommRingCat.comp_apply,
    graph_left (first g),graph_right (second g) _ _ (deck_open (over g) U)]
  rfl

end
end ACSP.Inversion.ProjectivePair.Cech.LocalFrameMap
