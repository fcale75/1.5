import ACSP.ThetaSquareCancel

/-! # The subgroup of pairs of lifts commuting with a bundle map -/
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


theorem lift_product (g h : T) :
    A.lift (g*h) = overComp (A.comp g h).symm (A.lift h) (A.lift g) := by
  have aux (s : X ⟶ X) (e : s = A.translate g ≫ A.translate h)
      (r : L ⟶ (pushforward s).obj L)
      (hr : (e ▸ r) = composeTheta (A.lift h) (A.lift g)) :
      r = overComp e.symm (A.lift h) (A.lift g) := by
    subst s
    rw [show r = composeTheta (A.lift h) (A.lift g) from hr]
    have eq : (combineImages (A.translate h) (rfl : A.translate g ≫ A.translate h =
        A.translate g ≫ A.translate h)).hom.app L =
        (pushforwardComp (A.translate g) (A.translate h)).hom.app L := by
      apply Scheme.Modules.hom_ext
      intro U
      rw [combine_app]
      change L.presheaf.map (𝟙 _) = 𝟙 _
      rw [L.presheaf.map_id]
    rw [overComp,eq]
    rfl
  exact aux _ (A.comp g h) _ (A.multiply g h)

variable (a : L ⟶ (pushforward f).obj P)

theorem square_product {g g' : T} {h h' : V}
    (r : LiftSquare f a (A.lift g) (B.lift h)) :
    LiftSquare f a (A.lift (g'*g)) (B.lift (h'*h)) ↔
      LiftSquare f a (A.lift g') (B.lift h') := by
  have := A.iso g
  have := A.invertible g
  rw [A.lift_product,B.lift_product]
  exact ⟨r.cancel _ _,fun e => r.compose e _ _⟩

theorem square_one : LiftSquare f a (A.lift 1) (B.lift 1) := by
  have aux (s : X ⟶ X) (e : s = 𝟙 X) (r : L ⟶ (pushforward s).obj L)
      (hr : (e ▸ r) = scalarTheta L p 1)
      (t : X ⟶ X) (d : t = 𝟙 X) (q : P ⟶ (pushforward t).obj P)
      (hq : (d ▸ q) = scalarTheta P p 1) : LiftSquare f a r q := by
    subst s t
    have one (M : X.Modules) : scalarTheta M p 1 = (pushforwardId X).inv.app M := by
      have eq : scalarMap p M 1 = 𝟙 M := by
        ext U x
        change scalars p U 1 • x = x
        rw [map_one,one_smul]
      rw [scalarTheta,eq,Category.id_comp]
    rw [show r = scalarTheta L p 1 from hr,show q = scalarTheta P p 1 from hq,one,one]
    exact LiftSquare.identity
  have goal (g : T) (h : V) (eg : g = C.scalar 1) (eh : h = C'.scalar 1) :
      LiftSquare f a (A.lift g) (B.lift h) := by
    subst g h
    exact aux _ (A.fixed 1) _ (A.central 1) _ (B.fixed 1) _ (B.central 1)
  exact goal _ _ (map_one _).symm (map_one _).symm

def compatiblePairs : Subgroup (T × V) where
  carrier := {x | LiftSquare f a (A.lift x.1) (B.lift x.2)}
  one_mem' := A.square_one B a
  mul_mem' := fun {x y} hx hy => (A.square_product B a (g := y.1) (h := y.2)
    (g' := x.1) (h' := x.2) hy).mpr hx
  inv_mem' := by
    intro x hx
    apply (A.square_product B a hx).mp
    change LiftSquare f a (A.lift (x.1⁻¹*x.1)) (B.lift (x.2⁻¹*x.2))
    rw [inv_mul_cancel,inv_mul_cancel]
    exact A.square_one B a

end ThetaLinearization

end
end ACSP.Inversion.ProjectivePair.Cech

