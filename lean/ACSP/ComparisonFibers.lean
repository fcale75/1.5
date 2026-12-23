import ACSP.PairingSquareCancel
import ACSP.ThetaComparisonCriterion

namespace ACSP.Inversion.ComparisonPairing
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open ProjectivePair.Cech LocalFrameMap
noncomputable section
set_option maxHeartbeats 3000000
variable {k : Type} [Field k] {X Y W V : Over (Spec (CommRingCat.of k))}
    [GrpObj X] {φ : X ⟶ Y} {L M : X.left.Modules} {H : (X ⨯ Y).left.Modules}

abbrev Family (φ : X ⟶ Y) (L : X.left.Modules) (H : (X ⨯ Y).left.Modules)
    (M : X.left.Modules) :=
  TensorPairing
    ((Scheme.Modules.pullback (prod.map (𝟙 X) φ).left).obj H)
    ((Scheme.Modules.pullback (prod.snd : X ⨯ X ⟶ X).left).obj M)
    ((Scheme.Modules.pullback ((prod.fst : X ⨯ X ⟶ X) * prod.snd).left).obj L)

variable (T : Family φ L H M) (l : locallyFreeOne H) (m : locallyFreeOne M)
    {w z a : W ⟶ X} {u : W ⟶ X ⨯ Y}

omit [GrpObj X] in
theorem first (hu : prod.lift w (z ≫ φ) = u) :
    (prod.lift w z).left ≫ (prod.map (𝟙 X) φ).left = u.left := by
  apply congrArg Over.Hom.left (show prod.lift w z ≫ prod.map (𝟙 X) φ = u from ?_)
  rw [prod.lift_map,Category.comp_id,hu]

theorem third (ha : w * z = a) :
    (prod.lift w z).left ≫ ((prod.fst : X ⨯ X ⟶ X) * prod.snd).left = a.left := by
  apply congrArg Over.Hom.left
    (show prod.lift w z ≫ ((prod.fst : X ⨯ X ⟶ X) * prod.snd) = a from ?_)
  rw [comp_mul,prod.lift_fst,prod.lift_snd,ha]

def atPoint (hu : prod.lift w (z ≫ φ) = u) (ha : w * z = a) :
    TensorPairing ((Scheme.Modules.pullback u.left).obj H)
      ((Scheme.Modules.pullback z.left).obj M) ((Scheme.Modules.pullback a.left).obj L) :=
  T.fiber l m (f := (prod.lift w z).left) (first hu)
    (congrArg Over.Hom.left (prod.lift_snd w z)) (third ha)

omit [GrpObj X] in
theorem change_point {g : V ⟶ W} {w₁ z₁ : V ⟶ X} (hw : g ≫ w = w₁) (hz : g ≫ z = z₁) :
    g.left ≫ (prod.lift w z).left = (prod.lift w₁ z₁).left := by
  apply congrArg Over.Hom.left (show g ≫ prod.lift w z = prod.lift w₁ z₁ from ?_)
  rw [prod.comp_lift,hw,hz]

omit [GrpObj X] in
theorem reindex_identity {A B C : Scheme.{0}} (P : A.Modules)
    {f : B ⟶ A} {g : C ⟶ B} {h : C ⟶ A} (e : g ≫ f = h) :
    Fiber.reindex e e (Iso.refl ((Scheme.Modules.pullback f).obj P)) = Iso.refl _ := by
  ext1
  simp [Fiber.reindex]

end
end ACSP.Inversion.ComparisonPairing
