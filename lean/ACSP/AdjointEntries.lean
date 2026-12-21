import ACSP.ProjectiveUnits
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # Rational coordinates on the projective unitary group -/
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

def ev (a : F) [Fact (∀ r : F, r^2 ≠ a + 0*r)] (K : Type) [Field K] [CharZero K]
    [IsAlgClosed K] :
    K ⊗[ℚ] (QuadraticAlgebra F a 0) ≃ₐ[K] ((QuadraticAlgebra F a 0 →ₐ[ℚ] K) → K) :=
  AlgEquiv.ofBijective (evaluation ℚ _ K) (evaluation_bijective ℚ _ K (AlgHom.card ℚ _ K))

def coefficient (x : G) (p : Entry) : R :=
  (ev a K).symm (fun τ => onUnits (x.val.2 τ) p)

theorem coefficient_apply (x : G) (τ : T) (p : Entry) :
    component τ (coefficient d x p) = onUnits (x.val.2 τ) p :=
  congrFun ((ev a K).apply_symm_apply (fun υ => onUnits (x.val.2 υ) p)) τ

theorem coefficient_transport (γ : Gal(K/ℚ)) (x : G) (p : Entry) :
    coefficient d (transport d γ x) p = changeField a γ (coefficient d x p) := by
  apply (ev a K).injective
  funext τ
  change component τ _ = component τ _
  rw [coefficient_apply,evaluation_transport,coefficient_apply,transport_snd,onUnits_map]

variable (b : Basis J ℚ (QuadraticAlgebra F a 0))

omit [IsAlgClosed K] in
theorem repr_transport (γ : Gal(K/ℚ)) (x : R) (i : J) :
    (b.baseChange K).repr (changeField a γ x) i = γ ((b.baseChange K).repr x i) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [map_add,map_add,map_add,Finsupp.add_apply,Finsupp.add_apply,hx,hy,map_add]
  | tmul z x =>
    rw [changeField,Algebra.TensorProduct.map_tmul,Basis.baseChange_repr_tmul,
      Basis.baseChange_repr_tmul,AlgHom.id_apply]
    exact (map_smul γ.toLinearEquiv (b.repr x i) z).symm

def entries (q : Q) (u : Entry × J) : K :=
  (b.baseChange K).repr (coefficient d (Quotient.out q) u.1) u.2

theorem entries_mk (x : G) (p : Entry) (i : J) :
    entries d b (π x) (p,i) = (b.baseChange K).repr (coefficient d x p) i := by
  have eq : π (Quotient.out (π x)) = π x := QuotientGroup.out_eq' _
  have same : coefficient d (Quotient.out (π x)) p = coefficient d x p := by
    apply (ev a K).injective
    funext τ
    change component τ _ = component τ _
    rw [coefficient_apply,coefficient_apply]
    exact (quotient_iff d _ _).mp eq τ p
  unfold entries
  rw [same]

theorem entries_injective : Function.Injective (entries (K := K) d b) := by
  intro q r h
  obtain ⟨x,rfl⟩ := (QuotientGroup.mk'_surjective (Subgroup.center (G))) q
  obtain ⟨y,rfl⟩ := (QuotientGroup.mk'_surjective (Subgroup.center (G))) r
  apply (quotient_iff d x y).mpr
  intro τ p
  have eq : coefficient d x p = coefficient d y p := by
    apply (b.baseChange K).repr.injective
    apply Finsupp.ext
    intro i
    rw [← entries_mk,← entries_mk,h]
  rw [← coefficient_apply d x τ p,← coefficient_apply d y τ p,eq]

theorem entries_transport (γ : Gal(K/ℚ)) (x : G) :
    entries d b (π (transport d γ x)) = γ ∘ entries d b (π x) := by
  funext ⟨p,i⟩
  rw [Function.comp_apply,entries_mk,entries_mk,coefficient_transport,repr_transport]

end
end ACSP.Picard.Sim.Geometric
