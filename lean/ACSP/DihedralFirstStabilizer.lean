import ACSP.DihedralFirstAction

/-! # The projection of the bundle group has image the translation stabilizer -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Scheme.Modules
noncomputable section
set_option maxHeartbeats 1200000
variable {k K : Type} [Field k] [Group K]
    {X : Scheme.{0}} {p : X ⟶ Spec (CommRingCat.of k)} {L M : X.Modules}
    {D : Motions p K} {f : X ⟶ X}

theorem iso_of_lift [IsIso f] (a : L ⟶ (pushforward f).obj M) [IsIso a] :
    ∃ i : (pullback f).obj L ≅ M, alongSection i = a := by
  have : (pushforward f).IsEquivalence := translation_equivalence f
  let E := (pullbackPushforwardAdjunction f).homEquiv L M
  have : IsIso (E.symm a) := by
    unfold E
    rw [Adjunction.homEquiv_counit]
    infer_instance
  exact ⟨asIso (E.symm a),E.apply_symm_apply a⟩

namespace Motions

theorem projection_image (D : Motions p K) (L : X.Modules) (x : K) :
    Nonempty ((pullback (D.move x)).obj L ≅ L) ↔ ∃ g : Pair D L, Pair.projection g = x := by
  constructor
  · rintro ⟨i⟩
    have := D.iso x
    exact ⟨⟨x,D.move x,rfl,alongSection i,LiftSquare.along_isIso i⟩,rfl⟩
  · rintro ⟨⟨y,t,he,a,ha⟩,rfl⟩
    subst t
    have := D.iso y
    exact ⟨(iso_of_lift a).choose⟩

end Motions
end
end ACSP.Inversion.ProjectivePair.Cech
