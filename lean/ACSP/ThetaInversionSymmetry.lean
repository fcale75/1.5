import ACSP.ThetaSquareScalars
import ACSP.ThetaSquareExists

/-! # Conjugation by an isomorphism above inversion constructs the symmetry -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Scheme.Modules
noncomputable section
variable {X : Scheme.{0}} {L P : X.Modules} {t u f d : X ⟶ X}
    {a : L ⟶ (pushforward f).obj P} {α : L ⟶ (pushforward t).obj L}
    {β : P ⟶ (pushforward u).obj P}

set_option maxHeartbeats 800000

namespace ThetaLinearization
variable {k T K V J : Type} [Field k] [Group T] [Group K] [Group V] [Group J]
    {p : X ⟶ Spec (CommRingCat.of k)}
    {C : ThetaExtension k T K} {C' : ThetaExtension k V J}
    (A : ThetaLinearization p L C) (B : ThetaLinearization p P C')

variable {z : Spec (CommRingCat.of k) ⟶ X}
    (rat : z ≫ p = 𝟙 _) (free : LocalFrameMap.locallyFreeOne L)
    (i : (pullback f).obj L ≅ L)

include rat free in
theorem symmetry_exists [AlgebraicGeometry.IsIntegral X] [UniversallyClosed p]
    (over : f ≫ p = p) (onto : Function.Surjective C.q) (comm : ∀ x y : K, x * y = y * x)
    (sq : ∀ g, A.translate g⁻¹ ≫ f = f ≫ A.translate g) :
    ∃ S : C.Symmetry, ∀ g, LiftSquare f (alongSection i) (A.lift g) (A.lift (S.s g)) := by
  have pair (g : T) : ∃ h, C.q h = (C.q g)⁻¹ ∧
      (g,h) ∈ A.compatiblePairs A (alongSection i) := by
    obtain ⟨h,⟨e,d⟩,_⟩ := A.unique_match A rat free i g g⁻¹ (sq g)
    exact ⟨h,e.trans (map_inv _ _),d⟩
  choose s hs hr using pair
  have fix (c : kˣ) : s (C.scalar c) = C.scalar c := by
    apply A.pair_unique A rat free i (hr _) (A.scalar_pair over _ c)
    rw [hs,(C.exactness _).mpr ⟨c,rfl⟩,inv_one]
  let S : T →* T := {
    toFun := s
    map_one' := by simpa using fix 1
    map_mul' := by
      intro g h
      apply A.pair_unique A rat free i (hr _)
        ((A.compatiblePairs A (alongSection i)).mul_mem (hr g) (hr h))
      rw [hs,map_mul,map_mul,hs,hs,mul_inv_rev,comm] }
  exact ⟨⟨onto,S,fix,hs⟩,hr⟩

end ThetaLinearization

end
end ACSP.Inversion.ProjectivePair.Cech

