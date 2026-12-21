import ACSP.SplitUnitaryFunctor

/-! # The rational alternating pairing at a completely split prime -/
namespace ACSP.Picard.Sim.Geometric
open Matrix NumberField Hermitian.QuaternionModel QuadraticAlgebra Auxiliary NegativeLines
open scoped Matrix MatrixGroups TensorProduct
noncomputable section
variable {F K : Type} [Field F] [NumberField F] [Field K] [CharZero K]
    {a : F} [Fact (∀ r : F, r^2 ≠ a + 0*r)]
local notation "E" => QuadraticAlgebra F a 0
local instance : NumberField E := NumberField.of_module_finite F E
local notation "I" => F →ₐ[ℚ] K
local notation "T" => (QuadraticAlgebra F a 0) →ₐ[ℚ] K
local notation "C" => Fintype.card (T) = Module.finrank ℚ E
local notation "δ" => (QuadraticAlgebra.omega : QuadraticAlgebra F a 0)
local notation "J" => (QuadraticAlgebra F a 0 →ₐ[ℚ] K) × Fin 3
local notation "V" => ((QuadraticAlgebra F a 0 →ₐ[ℚ] K) × Fin 3) → K
variable (d : Fin 3 → Fˣ)

theorem split_trace (count : C) (x : E) :
    algebraMap ℚ K (Algebra.trace ℚ E x) = ∑ τ : T, τ x := by
  let ρ : K →ₐ[ℚ] AlgebraicClosure K := Algebra.algHom ℚ K (AlgebraicClosure K)
  let f := fun τ : T => ρ.comp τ
  have inj : Function.Injective f := by
    intro τ υ h
    exact AlgHom.ext fun z => ρ.injective (AlgHom.congr_fun h z)
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj,count.trans (AlgHom.card ℚ E (AlgebraicClosure K)).symm⟩)
  apply (show Function.Injective ρ from ρ.injective)
  rw [ρ.commutes,trace_eq_sum_embeddings (AlgebraicClosure K),map_sum]
  exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm

def otherIndex (z : J) : J := (bar z.1,z.2)

theorem otherIndex_twice (z : J) : otherIndex (otherIndex z) = z :=
  Prod.ext (bar_bar _) rfl

def traceWeight (z : J) : K := z.1 δ * below z.1 (d z.2).val

theorem traceWeight_ne (z : J) : traceWeight d z ≠ 0 :=
  mul_ne_zero ((map_ne_zero z.1).mpr PEL.root_nonzero)
    ((map_ne_zero (below z.1)).mpr (d z.2).ne_zero)

theorem traceWeight_bar (z : J) : traceWeight d (otherIndex z) = -traceWeight d z := by
  change bar z.1 δ * below (bar z.1) (d z.2).val = _
  rw [bar_apply,PEL.root_star,map_neg,below_bar,neg_mul]
  rfl

def localPair (x y : V) : K :=
  ∑ z : J, traceWeight d z * x z * y (otherIndex z)

def rationalVector (K : Type) [Field K] [CharZero K] (x : Fin 3 → E) :
    ((QuadraticAlgebra F a 0 →ₐ[ℚ] K) × Fin 3) → K := fun z => z.1 (x z.2)

theorem localPair_rational (count : C) (x y : Fin 3 → E) :
    localPair d (rationalVector K x) (rationalVector K y) =
      algebraMap ℚ K (PEL.pairing δ (diagonalForm a d) x y) := by
  rw [PEL.pairing_apply,split_trace count,localPair,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [map_mul,dotProduct,map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have diag : (diagonalForm a d *ᵥ star y) j =
      algebraMap F E (d j).val * star (y j) := by
    simp [diagonalForm,gramMatrix,mulVec,dotProduct,diagonal_apply,apply_ite (algebraMap F E)]
  rw [diag,map_mul,map_mul]
  change τ δ * τ (algebraMap F E (d j).val) * τ (x j) * τ (star (y j)) = _
  ring

end
end ACSP.Picard.Sim.Geometric
