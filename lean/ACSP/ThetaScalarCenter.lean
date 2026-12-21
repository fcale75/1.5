import ACSP.ThetaUniversalCommutator
import ACSP.ThetaDualVariation

/-! # The scalar centre of the theta group implies the tangent test

A first order point in the radical would have a lift commuting after
every base change with every lift. The scheme-theoretic centre being
the scalars forces the point to be the identity. Only the assertion
about the centre over the dual numbers is needed. -/
namespace ACSP.Inversion.ThetaScheme
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open ACSP.TwoLines.FiniteKernel TensorProduct KernelCoordinates
open Algebra.TensorProduct (productMap includeLeft includeRight)
noncomputable section
variable {k : Type} [Field k]
    {X Y : Over (Spec (CommRingCat.of k))} [GrpObj X] [GrpObj Y]
    {φ : X ⟶ Y} [IsMonHom φ]
    (H : ThetaScheme φ) (D : KernelCoordinates φ)
local notation "R₂" => D.R ⊗[k] D.R
variable {A B : Type} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]

/-- Test for membership in the centre after arbitrary extension of A. -/
def scalarCentreAt (A : Type) [CommRing A] [Algebra k A] : Prop :=
  ∀ x : base k A ⟶ H.T,
    (∀ (B : Type) [CommRing B] [Algebra k B] (i : A →ₐ[k] B) (y : base k B ⟶ H.T),
      Commute (H.pull i x) y) → ∃ a, H.scalar A a = x

variable [IsLocalRing D.R] [IsCommMonObj X]

theorem in_radical (v : D.R →ₐ[k] A)
    (e : ∀ (B : Type) [CommRing B] [Algebra k B] (i : A →ₐ[k] B) (g : D.R →ₐ[k] B),
      productMap (i.comp v) g (H.sectionPair D).pairing.val = 1)
    (i : A →ₐ[k] B) (y : base k B ⟶ H.T) :
    Commute (H.pull i (H.pull v (H.sectionPoint D))) y := by
  rw [pull_twice]
  have aux (g : D.R →ₐ[k] B) :
      Commute (H.pull (i.comp v) (H.sectionPoint D)) (H.pull g (H.sectionPoint D)) := by
    have h := H.commutator_eval D (i.comp v) g
    have u : Units.map (productMap (i.comp v) g).toMonoidHom (H.sectionPair D).pairing = 1 :=
      Units.ext (e B i g)
    rw [u,map_one,_root_.one_mul] at h
    exact h
  obtain ⟨a,eq⟩ := H.write_point D y
  exact eq.symm ▸ (H.central B a _).symm.mul_right (aux (H.coordinate D y))

theorem separates (center : H.scalarCentreAt A) (v : D.R →ₐ[k] A)
    (e : ∀ (B : Type) [CommRing B] [Algebra k B] (i : A →ₐ[k] B) (g : D.R →ₐ[k] B),
      productMap (i.comp v) g (H.sectionPair D).pairing.val = 1) :
    v = (Algebra.ofId k A).comp D.origin := by
  apply (D.pointEquivalence A).injective
  rw [origin_pull,← H.section_over D]
  exact ((H.extension A).exactness _).mpr
    (center _ (fun _ _ _ i y => H.in_radical D v e i y))

theorem derivative_injective (center : H.scalarCentreAt (DualNumber k))
    (f : D.R →ₗ[k] k) (h : ∀ a b, f (a*b) = D.origin a * f b + D.origin b * f a)
    (zero : contract f (H.sectionPair D).pairing.val = 0) : f = 0 := by
  apply Cartier.variation_trivial D.origin f h
  apply H.separates D center
  intro B _ _ i g
  rw [Cartier.variation_product,H.commutator_origin,zero,map_zero,mul_zero,add_zero]

theorem tangent_of_centre (center : H.scalarCentreAt (DualNumber k)) :
    (H.threeRings D).TangentTest :=
  ⟨D.origin,H.sectionPoint D,(H.lift_point (universal D)).choose_spec,
    H.derivative_injective D center⟩

theorem perfect_of_centre [IsAlgClosed k] (only : Subsingleton (D.R →ₐ[k] k))
    (center : H.scalarCentreAt (DualNumber k)) : (H.threeRings D).Perfect :=
  (H.threeRings D).perfect_of_tangent only (H.tangent_of_centre D center)

end
end ACSP.Inversion.ThetaScheme
