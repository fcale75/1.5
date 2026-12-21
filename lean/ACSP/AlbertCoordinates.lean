import ACSP.AdelicMorphisms
import ACSP.AdelicMove

/-!
# Ambient finite adelic coordinates for the Albert group

Read an automorphism and its inverse on rational vectors in the
Albert algebra. Scalar coordinates are taken by arbitrary rational
linear forms. The support condition concerns the ambient group only.
-/
namespace ACSP.Cayley.Double
open Matrix Arithmetic Arithmetic.Adelic Hermitian Hermitian.QuaternionModel NumberField
open Arithmetic.AmbientPlane.LocalActions Detection Topology IsDedekindDomain
open scoped Matrix NumberField.AdeleRing
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable {F V A : Type} [Field F] [NumberField F] [NonAssocRing V] [Module F V] [StarRing V]
    [IsScalarTower F V V] [SMulCommClass F V V] {d : Fˣ} {S : ScalarStar F V}
    [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [T2Space A]
local notation "Γ" => automorphisms (weights d) S
local notation "J" => space (weights d) S
local notation "idx" => Bool × J × (Mat V →ₗ[F] F)
variable {ρ : automorphisms (weights d) S →* A}

structure FiniteCoordinates (ρ : Γ →* A) where
  I : Type
  test : I → idx
  entries : A → I → 𝔸ᶠ[F]
  closed : IsClosedEmbedding entries
  rational : ∀ (x : Γ) (i : I), entries (ρ x) i =
    algebraMap F 𝔸ᶠ[F] ((test i).2.2 ((oriented x (test i).1).val (test i).2.1).val)

namespace FiniteCoordinates
variable (E : FiniteCoordinates (d := d) (S := S) ρ) {U : Type} [Group U] (z : HeightOneSpectrum (𝓞 F))
    (v : ACSP.Detection.Factor U A)

def Supported : Prop :=
  ∀ a : A, (∀ w, w ≠ z → ∀ j, E.entries a j w = E.entries 1 j w) → a = v.incl (v.proj a)

variable {D : Type} [DivisionRing D] [StarRing D] [Algebra F D]
    (B : QuaternionModel F D) (W : Coordinates F D V)
local notation "H" => gram (D := D) (d:F)
local notation "L" => FiniteIsometries.groups B (rowWeights d)
local notation "δ" => MonoidHom.comp (FiniteIsometries.diagonal B (rowWeights d))
    (MulEquiv.toMonoidHom (MulEquiv.symm (columnEquiv B d)))

set_option maxHeartbeats 900000 in
theorem extend_plane (dense : DenseRange δ) (sp : E.Supported z v) :
    ∃ η : (L).H →* A, Continuous η ∧
      (∀ x, ρ (W.subgroup B d S x) = η ((δ) x)) ∧
      ∀ y, η (((L).factor z).incl y) = v.incl (v.proj (η (((L).factor z).incl y))) := by
  let e := ρ.comp (W.subgroup B d S)
  have h (a : E.I) : ∃ f : isometries H → F, Scalar δ f ∧
      ∀ x, E.entries (e x) a = algebraMap F 𝔸ᶠ[F] (f x) := by
    exact ⟨_,adelic_oriented B d W S (E.test a).2.1 (E.test a).1 (E.test a).2.2,
      fun x => E.rational (W.subgroup B d S x) a⟩
  obtain ⟨η,ct,eq,loc⟩ := extend_map (e := e) dense E.closed h
  refine ⟨η,ct,fun x => (eq x).symm,?_⟩
  intro y
  apply sp
  intro w ne j
  have q : ((L).factor z).incl y w = (1 : (L).H) w := (L).disjoint ne y
  simpa only [map_one] using loc w _ _ q j

end FiniteCoordinates
end
end ACSP.Cayley.Double
