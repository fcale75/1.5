import ACSP.CechCompositeIso
import ACSP.ThetaFiberSquare

/-! # Evaluating a trivialization of the difference of two line bundles

For f invariant by y, write i : f*M ≅ f*L. The inverse of i is a
trivializing section of f*(M ⊗ L⁻¹). We use its value at z+y divided
by its value at z. Thus i(z) = a i(z+y). -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Scheme.Modules LocalFrameMap
noncomputable section
variable {X : Scheme.{0}} {k : Type} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}
    {L M N : X.Modules} {f r t x y : X ⟶ X}

namespace DeckValue
set_option maxHeartbeats 1200000


def value (p : X ⟶ Spec (CommRingCat.of k)) (f : X ⟶ X)
    (M L : X.Modules) (e : y ≫ f = f) (a : kˣ) : Prop :=
  ∃ i : (pullback f).obj M ≅ (pullback f).obj L,
    alongSection i = scalarMap p M a.val ≫
      overComp e (alongSection i) (bundleTransition L e)

theorem across (over : f ≫ p = p)
    (b : L ⟶ (pushforward f).obj M) (a : k) :
    scalarMap p L a ≫ b = b ≫ (pushforward f).map (scalarMap p M a) := by
  apply Scheme.Modules.hom_ext
  intro U
  ext z
  change b.app U (scalars p U a • z) =
    scalars p (f ⁻¹ᵁ U) a • (show Γ(M,f ⁻¹ᵁ U) from b.app U z)
  refine (b.app_smul (scalars p U a) z).trans ?_
  rw [← scalar_pull p over]
  rfl

theorem scale (over : f ≫ p = p) (e : x ≫ f = r)
    (b : L ⟶ (pushforward f).obj M) (d : M ⟶ (pushforward x).obj N) (a : k) :
    overComp e b (scalarMap p M a ≫ d) = scalarMap p L a ≫ overComp e b d := by
  rw [overComp,overComp,Functor.map_comp,Category.assoc,← Category.assoc (scalarMap _ _ _),
    across over,Category.assoc]

theorem lift_map (L : X.Modules) (e : x ≫ f = r)
    (i : (pullback r).obj L ≅ N) :
    overComp e (pull f L) (alongSection (transitionIso L e ≪≫ i)) = alongSection i := by
  rw [PointImage.along_post]
  have nat := (combineImages f e).hom.naturality i.hom
  change (pushforward f).map ((pushforward x).map i.hom) ≫ _ = _ ≫ (pushforward r).map i.hom at nat
  rw [overComp,Functor.map_comp,Category.assoc,nat,← Category.assoc,← Category.assoc]
  change overComp e (pull f L) (bundleTransition L e) ≫ _ = _
  rw [transition_unit,alongSection,Adjunction.homEquiv_unit]

theorem compare {a : kˣ} (over : t ≫ p = p) (e : y ≫ f = f) (d : f ≫ t = r)
    (h : value p f ((pullback t).obj L) L e a)
    (w : y ≫ r = r) :
    ∃ i : (pullback r).obj L ≅ (pullback f).obj L,
      alongSection i = scalarMap p L a.val ≫
        overComp w (alongSection i) (bundleTransition L e) := by
  obtain ⟨i,hi⟩ := h
  refine ⟨(transitionIso L d).symm ≪≫ i,?_⟩
  have eq := lift_map L d ((transitionIso L d).symm ≪≫ i)
  rw [← Iso.trans_assoc,Iso.self_symm_id,Iso.refl_trans] at eq
  rw [← eq,overComp_assoc d e w d,← scale over,← hi]

end DeckValue
end
end ACSP.Inversion.ProjectivePair.Cech
