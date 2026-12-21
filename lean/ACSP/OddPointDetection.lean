import ACSP.OddCohomologySystem

/-! # Detecting the endomorphism identities on geometric points -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory MonObj
open LocalFrameMap
noncomputable section

variable {k : Type} [Field k] {X : Over (Spec (CommRingCat.of k))} [GrpObj X]

set_option maxHeartbeats 800000

namespace OddCohomology
open scoped Classical

variable [IsProper X.hom] [IsReduced X.left] [IsAlgClosed k]
    {G : Type} [AddCommGroup G]
    (u : Multiplicative G ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X))

local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))

theorem detect (f g : X ⟶ X)
    (eq : ∀ z : G, u (.ofAdd z) ≫ f = u (.ofAdd z) ≫ g) : f.left = g.left := by
  have : LocallyOfFiniteType (f.left ≫ X.hom) := by rw [Over.w f]; infer_instance
  apply AlgebraicGeometry.ext_of_apply_eq X.hom Set.univ isClosed_univ.isLocallyClosed dense_univ
    _ ((Over.w f).trans (Over.w g).symm)
  intro x _ hx
  let a : pt ⟶ X := Over.homMk (pointOfClosedPoint X.hom x hx)
    (pointOfClosedPoint_comp X.hom x hx)
  obtain ⟨z,hz⟩ := u.surjective a
  have t := eq z.toAdd
  change u z ≫ f = u z ≫ g at t
  rw [hz] at t
  have b : a.left (IsLocalRing.closedPoint k) = x :=
    pointOfClosedPoint_apply X.hom x hx _
  rw [← b]
  exact congrArg (fun m : pt ⟶ X => m.left (IsLocalRing.closedPoint k)) t

variable {O : Type} [Semiring O] (ev : O →+* AddMonoid.End G)

def realizes (v : O) (f : X ⟶ X) : Prop :=
  ∀ z : G, u (.ofAdd z) ≫ f = u (.ofAdd (ev v z))

theorem detects_scalar (j : OddIndex) (f : X ⟶ X) (hf : realizes u ev (j.n • 1) f) :
    f.left = times X j := by
  apply detect u f ((𝟙 X)^j.n)
  intro z
  rw [hf,comp_pow,Category.comp_id,map_nsmul,map_one]
  change u (.ofAdd (j.n • z)) = _
  rw [ofAdd_nsmul,map_pow]

theorem detects_product (a b : O) (f g h : X ⟶ X) (hf : realizes u ev a f)
    (hg : realizes u ev b g) (hh : realizes u ev (b*a) h) : f.left ≫ g.left = h.left := by
  apply detect u (f ≫ g) h
  intro z
  rw [← Category.assoc,hf,hg,hh,map_mul]
  rfl
end OddCohomology

end
end ACSP.Inversion.ProjectivePair.Cech

