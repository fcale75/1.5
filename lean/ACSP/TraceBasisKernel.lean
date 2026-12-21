import ACSP.TraceIntegralBasis

/-! # Trace coordinates detect the integer lattice even at ramified places -/
namespace ACSP.Arithmetic.HamiltonSplit
open Hermitian Module Topology NumberField IsDedekindDomain Filter Inversion Sp Sp.Parameter
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
  OddPlace.prime_fact OddPlace.padicAlgebra OddPlace.scalar_continuous OddPlace.finite
open scoped Classical
variable {F J : Type} [Field F] [NumberField F] [Fintype J] [DecidableEq J]
    (v w : OddPlace F)
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Kᵥ" => FieldAt v
local notation "Kᵥ'" => FieldAt w
local notation "σᵥ" => algebraMap F (FieldAt v)
local notation "σᵥ'" => algebraMap F (FieldAt w)
namespace OddPlace


variable {b : Basis J ℚ F}

omit [Fintype J] [DecidableEq J] in
theorem IntegerBasis.local_mem (U : IntegerBasis b) (j : J) : σᵥ (b j) ∈ ringAt v := by
  obtain ⟨a,h⟩ := U.integral j
  rw [← h]
  exact HeightOneSpectrum.coe_algebraMap_mem (𝓞 F) F v.val a

theorem IntegerBasis.trace_test (U : IntegerBasis b) (x : Kᵥ) :
    (∀ j, v.traceCoordinates b x j ∈ PadicInt.subring v.p) ↔ x ∈ ringAt v := by
  constructor
  · intro h
    rw [← v.local_sum b x]
    exact (ringAt v).sum_mem fun j _ =>
      (ringAt v).mul_mem (U.local_mem v j) (base_mem v _ (h j))
  exact fun hx => U.detect v.odd _ (integral_combination v b x hx)

def rowTrace : (Fin 2 → Kᵥ) →+ (Fin 2 → ℚ_[v.p]) where
  toFun y i := v.localTrace (y i)
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

theorem IntegerBasis.row_test (U : IntegerBasis b) (y : Fin 2 → Kᵥ) :
    (∀ j i, v.rowTrace (σᵥ (b.traceDual j) • y) i ∈ PadicInt.subring v.p) ↔
      ∀ i, y i ∈ ringAt v := by
  rw [forall_comm]
  apply forall_congr'
  intro i
  rw [← U.trace_test v (y i)]
  simp only [rowTrace,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Pi.smul_apply,smul_eq_mul,
    traceCoordinates,mul_comm (y i)]

open Matrix
theorem rowTrace_mul (y : Fin 2 → Kᵥ) (M : Matrix (Fin 2) (Fin 2) ℚ_[v.p]) :
    v.rowTrace (y ᵥ* M.map (algebraMap ℚ_[v.p] Kᵥ)) = v.rowTrace y ᵥ* M := by
  funext i
  change Algebra.trace ℚ_[v.p] Kᵥ ((y ᵥ* M.map (algebraMap ℚ_[v.p] Kᵥ)) i) = _
  rw [vecMul,vecMul,dotProduct,dotProduct,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.map_apply,mul_comm,← Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]
  rfl

end OddPlace

end
end ACSP.Arithmetic.HamiltonSplit

