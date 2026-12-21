import ACSP.ThetaSquareConjugate
import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-! # Scalar pairs lie in the graph above an automorphism -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Scheme.Modules
noncomputable section
variable {X : Scheme.{0}} {L P : X.Modules} {t u f d : X ⟶ X}
    {a : L ⟶ (pushforward f).obj P} {α : L ⟶ (pushforward t).obj L}
    {β : P ⟶ (pushforward u).obj P}

set_option maxHeartbeats 800000

namespace LiftSquare

theorem along_isIso [IsIso f] (i : (pullback f).obj L ≅ P) : IsIso (alongSection i) := by
  have : (pushforward f).IsEquivalence := translation_equivalence f
  rw [alongSection,Adjunction.homEquiv_unit]
  infer_instance

theorem diagonal {k : Type} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}
    (over : f ≫ p = p) (b : L ⟶ (pushforward f).obj L) (c : k) :
    LiftSquare f b (scalarTheta L p c) (scalarTheta L p c) := by
  have id := (over_iff (Category.comp_id f) (Category.id_comp f)).mp
    (identity (a := b))
  rw [overComp_id] at id
  have e : b ≫ (pushforward f).map (scalarMap p L c) = scalarMap p L c ≫ b :=
    (scalar_equivariant p L over b c).symm
  have h : overComp (Category.comp_id f) (scalarTheta L p c) b = scalarMap p L c ≫ b := by
    rw [scalarTheta,overComp,Category.assoc]
    exact congrArg (fun x => scalarMap p L c ≫ x) id
  rw [over_iff (Category.comp_id f) (Category.id_comp f),h,← e]
  symm
  rw [scalarTheta,overComp,Functor.map_comp,Category.assoc,← Category.assoc]
  exact overComp_id _

end LiftSquare

namespace ThetaLinearization
variable {k T K : Type} [Field k] [Group T] [Group K]
    {p : X ⟶ Spec (CommRingCat.of k)} {C : ThetaExtension k T K}
    (A : ThetaLinearization p L C)

theorem scalar_pair (over : f ≫ p = p) (b : L ⟶ (pushforward f).obj L) (c : kˣ) :
    LiftSquare f b (A.lift (C.scalar c)) (A.lift (C.scalar c)) := by
  have aux (s : X ⟶ X) (e : s = 𝟙 X) (r : L ⟶ (pushforward s).obj L)
      (hr : (e ▸ r) = scalarTheta L p c.val) : LiftSquare f b r r := by
    subst s
    rw [show r = scalarTheta L p c.val from hr]
    exact LiftSquare.diagonal over b c.val
  exact aux _ (A.fixed c) _ (A.central c)

end ThetaLinearization

end
end ACSP.Inversion.ProjectivePair.Cech

