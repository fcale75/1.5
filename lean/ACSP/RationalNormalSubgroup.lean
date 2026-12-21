import ACSP.AdjointEntries
import Mathlib.RingTheory.Nullstellensatz

/-! # Reduced normal subgroups defined over the rationals -/
namespace ACSP.Picard.Sim.Geometric
open Matrix NumberField Hermitian.QuaternionModel QuadraticAlgebra
open scoped Matrix MatrixGroups
noncomputable section
variable {F K : Type} [Field F] [NumberField F] [Field K] [CharZero K]
    {a : F} [Fact (∀ r : F, r^2 ≠ a + 0*r)]
local notation "E" => QuadraticAlgebra F a 0
local instance : NumberField E := NumberField.of_module_finite F E
local notation "I" => F →ₐ[ℚ] K
local notation "T" => (QuadraticAlgebra F a 0) →ₐ[ℚ] K
local notation "L" => GL (Fin 3) K
local notation "P" => ProjGenLinGroup (Fin 3) K
variable (d : Fin 3 → Fˣ)
open scoped TensorProduct
open Auxiliary NegativeLines
local notation "R" => K ⊗[ℚ] (QuadraticAlgebra F a 0)
local notation "M" => Matrix (Fin 3) (Fin 3) (R)
local notation "B" => GL (Fin 3) (R)
local notation "G" => (points a d K : Type)
local notation "C" => Fintype.card (T) = Module.finrank ℚ E
local notation "Q" => (G) ⧸ Subgroup.center (G)
local notation "π" => QuotientGroup.mk' (Subgroup.center (G))
open Module
variable [IsAlgClosed K] {J : Type}

open MvPolynomial
variable (b : Basis J ℚ (QuadraticAlgebra F a 0))

theorem invariant_of_equations (N : Subgroup (Q)) (D : Ideal (MvPolynomial (Entry × J) ℚ))
    (eq : ∀ x, x ∈ N ↔ entries d b x ∈ zeroLocus K D) : invariant d N := by
  intro γ x hx
  rw [eq,entries_transport]
  intro p hp
  have h := (eq _).mp hx p hp
  exact (comp_aeval_apply (entries d b (π x)) γ.toAlgHom p).symm.trans
    ((congrArg γ h).trans (map_zero γ))

variable [Normal ℚ K]

theorem normal_of_equations (N : Subgroup (Q)) (hn : N.Normal)
    (D : Ideal (MvPolynomial (Entry × J) ℚ))
    (eq : ∀ x, x ∈ N ↔ entries d b x ∈ zeroLocus K D) : N = ⊥ ∨ N = ⊤ :=
  (simple_over d).2.2 N hn (invariant_of_equations d b N D eq)

theorem radical_normal [Finite J] (N : Subgroup (Q)) (hn : N.Normal)
    (D : Ideal (MvPolynomial (Entry × J) ℚ))
    (eq : zeroLocus K D = entries d b '' (N : Set (Q))) :
    D.radical = vanishingIdeal ℚ {entries (K := K) d b 1} ∨
    D.radical = vanishingIdeal ℚ (Set.range (entries (K := K) d b)) := by
  have iff (x : Q) : x ∈ N ↔ entries d b x ∈ zeroLocus K D := by
    rw [eq]
    refine ⟨fun h => ⟨x,h,rfl⟩,?_⟩
    rintro ⟨y,hy,e⟩
    exact (entries_injective d b e) ▸ hy
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := K),eq]
  rcases normal_of_equations d b N hn D iff with e | e
  · left
    rw [e,Subgroup.coe_bot,Set.image_singleton]
  right
  rw [e,Subgroup.coe_top,Set.image_univ]

/-- In rational coordinates, the only radical ideals defining normal
subgroups of the adjoint group are those of the identity and the whole group. -/
def ReducedSimple (a : F) [Fact (∀ r : F, r^2 ≠ a + 0*r)] (d : Fin 3 → Fˣ) : Prop :=
  let K₀ := AlgebraicClosure ℚ
  let b₀ := Module.finBasis ℚ (QuadraticAlgebra F a 0)
  let G₀ := (points a d K₀) ⧸ Subgroup.center (points a d K₀)
  let e := entries (K := K₀) d b₀
  Function.Injective e ∧ ∀ (N : Subgroup G₀), N.Normal →
    ∀ D : Ideal (MvPolynomial (Entry × Fin (finrank ℚ (QuadraticAlgebra F a 0))) ℚ),
    D.IsRadical → zeroLocus K₀ D = e '' (N : Set G₀) →
    D = vanishingIdeal ℚ {e 1} ∨ D = vanishingIdeal ℚ (Set.range e)

theorem reduced_simple (a : F) [Fact (∀ r : F, r^2 ≠ a + 0*r)] :
    ReducedSimple a d := by
  refine ⟨entries_injective d _,?_⟩
  intro N hn D rad eq
  have h := radical_normal d (Module.finBasis ℚ (QuadraticAlgebra F a 0)) N hn D eq
  rwa [rad.radical] at h

end
end ACSP.Picard.Sim.Geometric
