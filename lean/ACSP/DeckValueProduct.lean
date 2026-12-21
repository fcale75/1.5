import ACSP.DeckValueUnique

/-! # The character of the kernel of a pullback -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Scheme.Modules LocalFrameMap
noncomputable section
variable {X : Scheme.{0}} {k : Type} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}
    {L M N : X.Modules} {f r t x y : X ⟶ X}

namespace DeckValue
set_option maxHeartbeats 1200000

variable {z : Spec (CommRingCat.of k) ⟶ X}
    (rat : z ≫ p = 𝟙 _) [AlgebraicGeometry.IsIntegral X] [UniversallyClosed p]
    (over : f ≫ p = p) (line : locallyFreeOne ((pullback f).obj L))

omit [AlgebraicGeometry.IsIntegral X] in
theorem trivial (p : X ⟶ Spec (CommRingCat.of k))
    (i : (pullback f).obj M ≅ (pullback f).obj L) :
    value p f M L (Category.id_comp f) 1 := by
  refine ⟨i,?_⟩
  have one : scalarMap p M (1 : kˣ).val = 𝟙 M := by
    ext U x
    change scalars p U 1 • x = x
    rw [map_one,one_smul]
  rw [transition_identity,overComp_id,one,Category.id_comp]

include rat over line in
theorem product {a b : kˣ} {e : x ≫ f = f} {d : y ≫ f = f}
    (v : value p f M L e a) (w : value p f M L d b)
    (c : x ≫ y = t) (h : t ≫ f = f) : value p f M L h (a*b) := by
  obtain ⟨i,hi⟩ := w
  have hv := independent rat over line v i
  have mul : scalarMap p M b.val ≫ scalarMap p M a.val = scalarMap p M (a*b).val := by
    ext U z
    change scalars p U a.val • scalars p U b.val • z = scalars p U (a.val*b.val) • z
    rw [← mul_smul,map_mul]
  refine ⟨i,?_⟩
  rw [← transition_composite L d c e h,← overComp_assoc d c e h,← mul,Category.assoc]
  have q := congrArg (fun g => overComp e g (bundleTransition L e)) hi
  change overComp e (alongSection i) _ = overComp e (scalarMap p M b.val ≫ _) _ at q
  rw [overComp,overComp,Category.assoc (scalarMap p M b.val)] at q
  apply hv.trans
  rw [overComp,q,← Category.assoc,← Category.assoc (scalarMap p M b.val)]
  have comm : scalarMap p M a.val ≫ scalarMap p M b.val = scalarMap p M (a*b).val := by
    ext U z
    change scalars p U b.val • scalars p U a.val • z = scalars p U (a.val*b.val) • z
    rw [← mul_smul,map_mul,mul_comm]
  rw [comm,mul]
  rfl

end DeckValue
end
end ACSP.Inversion.ProjectivePair.Cech
