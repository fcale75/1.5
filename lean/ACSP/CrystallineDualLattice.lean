import ACSP.LiuIntegralComparison
import ACSP.ParityLocalLattice

/-! # Applying Liu to a finite field of definition

An integral model of the dual gives a model of the original representation
by inverse transpose. In particular the crystalline hypothesis need only
refer to vector spaces over fields. -/
namespace ACSP.TwoLines.LatticeAtTwo
open Module Matrix OddDivision Hecke
open scoped Matrix
noncomputable section
local notation "Z₂" => ℤ_[2]
local notation "Q₂" => ℚ_[2]
open LocalInertia FiniteIdeles NumberField IsDedekindDomain Hermitian
open Arithmetic.FiniteIsometries Arithmetic.FiniteIsometries.AtOdd
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
local notation "K₂" => PadicAlgCl 2

variable {G : Type} [Group G] {E : IntermediateField ℚ_[2] (PadicAlgCl 2)}
    (T : G →* GL (Fin 2) (order E)) {ρ : G →* GL (Fin 2) (PadicAlgCl 2)}

theorem primal.continuous [TopologicalSpace G] [IsTopologicalGroup G]
    (ct : ∀ i j, Continuous (fun g => (T g).val i j)) :
    ∀ i j, Continuous (fun g => (primal T g).val i j) :=
  dualTwo_continuous ((GeneralLinearGroup.map (order E).subtype).comp T)
    (fun i j => continuous_subtype_val.comp (ct i j))

theorem primal.descent (b : GL (Fin 2) K₂)
    (eq : ∀ g, (order K₂).subtype.mapMatrix ((T g).val.map (orderMap E)) =
      (b⁻¹ * (dualTwo.comp ρ) g * b).val) :
    ∃ c : GL (Fin 2) K₂, ∀ g, GeneralLinearGroup.map E.val.toRingHom (primal T g) =
      c⁻¹ * ρ g * c := by
  refine ⟨dualTwo b,fun g => ?_⟩
  let A := GeneralLinearGroup.map (order E).subtype (T g)
  have act : GeneralLinearGroup.map E.val.toRingHom A = b⁻¹ * dualTwo (ρ g) * b :=
    Units.ext (eq g)
  have natural : GeneralLinearGroup.map E.val.toRingHom (dualTwo A) =
      dualTwo (GeneralLinearGroup.map E.val.toRingHom A) := by
    apply Units.ext
    change ((A⁻¹).valᵀ).map E.val.toRingHom =
      ((GeneralLinearGroup.map E.val.toRingHom A)⁻¹).valᵀ
    rw [← map_inv]
    rfl
  change GeneralLinearGroup.map E.val.toRingHom (dualTwo A) = _
  rw [natural,act,map_mul,map_mul,map_inv,dualTwo_twice]

/-- The interval on the underlying Q₂-space for every finite model.
There is no prescribed lattice in this condition. -/
def crystalline01 [TopologicalSpace G] (C : CrystallineInterval G)
    (ρ : G →* GL (Fin 2) K₂) : Prop :=
  ∀ (E : IntermediateField Q₂ K₂) [FiniteDimensional Q₂ E] (r : G →* GL (Fin 2) E),
    (∀ i j, Continuous (fun g => (r g).val i j)) →
    (∃ c : GL (Fin 2) K₂, ∀ g, GeneralLinearGroup.map E.val.toRingHom (r g) =
      c⁻¹ * ρ g * c) → C (rationalAction r) 0 1

variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)}

set_option maxHeartbeats 1900000
theorem crystalline01.lattices (C : CrystallineInterval (Galois (v.adicCompletion F)))
    (liu : Liu (integralGalois v) C) (dual : C.duality)
    (π : Galois (v.adicCompletion F) →* GL (Fin 2) K₂)
    (crys : crystalline01 C π) :
    LocalLattices v (dualTwo.comp π) := by
  rintro E fin T ct ⟨b,h⟩
  exact liu.columns dual T (crys E (primal T) (primal.continuous T ct)
    (primal.descent T b h))

end
end ACSP.TwoLines.LatticeAtTwo
