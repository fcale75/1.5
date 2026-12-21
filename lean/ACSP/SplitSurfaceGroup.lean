import ACSP.SplitRationalPoints

/-! # The split group and the homomorphism in the ball quotient tower -/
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

open Auxiliary NegativeLines
variable {t : ℕ} [Fact t.Prime]

def LocalIdentification (τ : (F →ₐ[ℚ] ℚ_[t]) → E →+* ℚ_[t]) : Prop :=
  ∃ (count : Fintype.card (E →ₐ[ℚ] ℚ_[t]) = Module.finrank ℚ E)
    (e : extended d count ≃* GroupAt ℚ_[t] (F →ₐ[ℚ] ℚ_[t])),
    ∀ x : GU (diagonalForm a d),
      e ⟨extendPair ℚ_[t] x.val,rational_equation d count x⟩ =
        atSplit τ (fun _ => 1) x.val

theorem local_identification (split : SplitAt E t)
    (τ : (F →ₐ[ℚ] ℚ_[t]) → E →+* ℚ_[t])
    (ex : ∀ i (x : F), τ i (algebraMap F E x) = i x) :
    LocalIdentification d τ := by
  let s := fun i => (τ i).toRatAlgHom
  have hs : Section s := fun i => AlgHom.ext (ex i)
  let e := (identify d split.count).trans (splitEquiv d s hs)
  refine ⟨split.count,e,fun x => Prod.ext rfl (funext fun i => ?_)⟩
  change allComponents split.count (extendPair ℚ_[t] x.val).2 (s i) =
    MulAut.conj (1 : GL (Fin 3) ℚ_[t]) (GeneralLinearGroup.map (τ i) x.val.2)
  rw [rational_component,MulAut.conj_apply,one_mul,inv_one,mul_one]
  rfl

theorem simple_geometric (a : F) [Fact (∀ r : F, r^2 ≠ a + 0*r)] :
    SimpleOver a d (AlgebraicClosure ℚ) := simple_over d

end
end ACSP.Picard.Sim.Geometric
