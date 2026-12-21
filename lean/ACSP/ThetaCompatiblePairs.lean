import ACSP.ThetaSquareFaithful

/-! # Uniqueness of a compatible lift above a specified point -/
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
    (rat : z ≫ p = 𝟙 _) (free : LocalFrameMap.locallyFreeOne P)
    (i : (pullback f).obj L ≅ P)

include rat free in
theorem central_pair {c : kˣ}
    (h : (C.scalar 1,C'.scalar c) ∈ A.compatiblePairs B (alongSection i)) : c = 1 := by
  have aux (s : X ⟶ X) (e : s = 𝟙 X) (r : L ⟶ (pushforward s).obj L)
      (hr : (e ▸ r) = scalarTheta L p 1)
      (t : X ⟶ X) (d : t = 𝟙 X) (q : P ⟶ (pushforward t).obj P)
      (hq : (d ▸ q) = scalarTheta P p c.val)
      (pair : LiftSquare f (alongSection i) r q) : c = 1 := by
    subst s t
    rw [show r = scalarTheta L p 1 from hr,show q = scalarTheta P p c.val from hq] at pair
    exact Units.ext (LiftSquare.central rat free i pair)
  exact aux _ (A.fixed 1) _ (A.central 1) _ (B.fixed c) _ (B.central c) h

include rat free in
theorem pair_unique {g : T} {h h' : V}
    (r : (g,h) ∈ A.compatiblePairs B (alongSection i))
    (t : (g,h') ∈ A.compatiblePairs B (alongSection i)) (eq : C'.q h = C'.q h') : h = h' := by
  have e := (A.compatiblePairs B (alongSection i)).mul_mem r
    ((A.compatiblePairs B (alongSection i)).inv_mem t)
  change (g*g⁻¹,h*h'⁻¹) ∈ _ at e
  obtain ⟨c,hc⟩ := (C'.exactness (h*h'⁻¹)).mp (by rw [map_mul,map_inv,eq,mul_inv_cancel])
  rw [mul_inv_cancel,← hc,← map_one C.scalar] at e
  rw [A.central_pair B rat free i e,map_one] at hc
  exact mul_inv_eq_one.mp hc.symm

def correspondence (rat : z ≫ p = 𝟙 _) (free : LocalFrameMap.locallyFreeOne P)
    (S : C.Symmetry) (S' : C'.Symmetry)
    (inv : ∀ g h, LiftSquare f (alongSection i) (A.lift g) (B.lift h) →
      LiftSquare f (alongSection i) (A.lift (S.s g)) (B.lift (S'.s h))) :
    ThetaExtension.Symmetry.Pullback S S' where
  graph := A.compatiblePairs B (alongSection i)
  equivariant := inv
  unique _ _ _ := A.pair_unique B rat free i

end ThetaLinearization

end
end ACSP.Inversion.ProjectivePair.Cech

