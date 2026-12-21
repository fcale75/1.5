import ACSP.FrameBasicOpen

/-! # The pullback of a frame trivializes the inverse image on every open

A smaller open in the inverse image need not be the inverse image of
an open. Test the universal property against direct images from that
smaller open. -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory
noncomputable section
variable {X Y : Scheme.{0}} {L : Y.Modules} {M : X.Modules} {U V : Y.Opens}

namespace LocalFrameMap

theorem FromOpen.mono (le : V ≤ U) (h : FromOpen L V) : FromOpen L U := by
  intro W
  have b := h (W ⊓ U)
  have eq : W ⊓ U ⊓ V = W ⊓ V := by rw [inf_assoc,inf_eq_right.mpr le]
  have comp : Function.Bijective (res L (inf_le_left : W ⊓ U ⊓ V ≤ W ⊓ U) ∘
      res L (inf_le_left : W ⊓ U ≤ W)) := by
    have aux (T : Y.Opens) (a : T ≤ W) (e : T = W ⊓ V) :
        Function.Bijective (res L a) := by
      subst T
      exact h W
    have r : res L (inf_le_left : W ⊓ U ⊓ V ≤ W ⊓ U) ∘ res L (inf_le_left : W ⊓ U ≤ W) =
        res L (inf_le_left.trans inf_le_left : W ⊓ U ⊓ V ≤ W) :=
      funext (SectionProduct.restrict_twice L _ _)
    rw [r]
    exact aux _ _ eq
  exact (b.of_comp_iff' _).mp comp

theorem inverseImage_frame (f : X ⟶ Y) {u : Γ(L,U)} (frame : FrameOn L U u) :
    FrameOn ((Scheme.Modules.pullback f).obj L) (f ⁻¹ᵁ U) (pullSection f L U u) := by
  intro W h
  apply generator_of_universal
  intro P hp
  have bij := pulled_universal f frame (hp.mono h)
  have r : Function.Bijective (res P h) := by
    have eq : W = (f ⁻¹ᵁ U) ⊓ W := (inf_eq_right.mpr h).symm
    have e := hp (f ⁻¹ᵁ U)
    exact (show ∀ (Z : X.Opens) (a : Z ≤ f ⁻¹ᵁ U), Z = (f ⁻¹ᵁ U) ⊓ W →
      Function.Bijective (res P a) from fun Z _ b => by subst Z; exact e) W h eq
  have full := r.comp bij
  exact (show (fun a : (Scheme.Modules.pullback f).obj L ⟶ P =>
      a.app W (res _ h (pullSection f L U u))) =
      res P h ∘ (fun a : (Scheme.Modules.pullback f).obj L ⟶ P =>
        a.app (f ⁻¹ᵁ U) (pullSection f L U u)) from
    funext (fun a => naturality a h _)).symm ▸ full

end LocalFrameMap
end
end ACSP.Inversion.ProjectivePair.Cech
