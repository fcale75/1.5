import ACSP.DeckTrivialization

/-! # The scalar of a deck transformation is intrinsic -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Scheme.Modules LocalFrameMap
noncomputable section
variable {X : Scheme.{0}} {k : Type} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}
    {L M N : X.Modules} {f r t x y : X ⟶ X}

namespace DeckValue
set_option maxHeartbeats 1200000

variable {z : Spec (CommRingCat.of k) ⟶ X}
    (rat : z ≫ p = 𝟙 _) [AlgebraicGeometry.IsIntegral X] [UniversallyClosed p]
    (free : locallyFreeOne N) (over : f ≫ p = p)

include rat free over in
theorem proportional (i j : (pullback f).obj M ≅ N) :
    ∃ c : kˣ, alongSection i = scalarMap p M c.val ≫ alongSection j := by
  obtain ⟨c,hc⟩ := along_constant rat free j (alongSection i)
  rw [← across over] at hc
  have nz : c ≠ 0 := by
    intro h
    rw [h,PointImage.scalar_zero,Limits.zero_comp] at hc
    exact LiftSquare.along_ne_zero rat free i hc
  exact ⟨Units.mk0 c nz,hc⟩

variable (line : locallyFreeOne ((pullback f).obj L)) {e : y ≫ f = f} {a b : kˣ}

include rat line over in
theorem exists_value (i : (pullback f).obj M ≅ (pullback f).obj L) (e : y ≫ f = f) :
    ∃ a, value p f M L e a := by
  obtain ⟨a,ha⟩ := proportional rat line over i (compositeIso e i (transitionIso L e))
  refine ⟨a,i,?_⟩
  rw [overComp,bundleTransition,composite_along]
  exact ha

include rat line over in
theorem independent (v : value p f M L e a)
    (i : (pullback f).obj M ≅ (pullback f).obj L) :
    alongSection i = scalarMap p M a.val ≫
      overComp e (alongSection i) (bundleTransition L e) := by
  obtain ⟨j,hj⟩ := v
  obtain ⟨c,hc⟩ := proportional rat line over i j
  have comm : scalarMap p M c.val ≫ scalarMap p M a.val =
      scalarMap p M a.val ≫ scalarMap p M c.val := by
    ext U x
    exact smul_comm (scalars p U a.val) (scalars p U c.val) x
  have h := congrArg (fun g => scalarMap p M c.val ≫ g) hj
  change scalarMap p M c.val ≫ alongSection j = scalarMap p M c.val ≫ _ at h
  rw [← Category.assoc,comm,Category.assoc] at h
  rw [hc,overComp,Category.assoc (scalarMap p M c.val)]
  exact h

include rat line over in
theorem unique (v : value p f M L e a) (w : value p f M L e b) : a = b := by
  obtain ⟨i,hi⟩ := v
  have hb := independent rat over line w i
  have eq := hi.symm.trans hb
  rw [overComp,bundleTransition,composite_along,across over,across over] at eq
  exact Units.ext (PointImage.scalar_detect rat line (LiftSquare.along_cancel _ eq))

end DeckValue
end
end ACSP.Inversion.ProjectivePair.Cech
