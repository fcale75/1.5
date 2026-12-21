import ACSP.TraceBasisKernel

/-! # The rational trace matrix paired with local trace coordinates -/
namespace ACSP.Arithmetic.HamiltonSplit
open Hermitian Module Topology NumberField IsDedekindDomain Filter Inversion Sp Sp.Parameter
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
  OddPlace.prime_fact OddPlace.padicAlgebra OddPlace.scalar_continuous OddPlace.finite
open scoped Classical
variable {F J : Type} [Field F] [NumberField F] [Fintype J] [DecidableEq J]

variable (v : OddPlace F) (b : Basis J ℚ F)
local notation "Kᵥ" => FieldAt v
local notation "Pᵥ" => ℚ_[OddPlace.p v]
local notation "σᵥ" => algebraMap F (FieldAt v)
local notation "ιᵥ" => algebraMap ℚ_[OddPlace.p v] (FieldAt v)
namespace OddPlace


theorem local_smul (a : Pᵥ) (x : Kᵥ) :
    v.localTrace (ιᵥ a * x) = a * v.localTrace x := by
  rw [← Algebra.smul_def]
  exact (Algebra.trace ℚ_[v.p] (FieldAt v)).map_smul a x

theorem expand_dual (z : F) :
    ∑ j, ιᵥ ((Algebra.trace ℚ F (z * b j) : ℚ) : Pᵥ) * σᵥ (b.traceDual j) = σᵥ z := by
  have eq := congrArg (σᵥ) (b.traceDual.sum_repr z)
  rw [map_sum] at eq
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) eq
  rw [Basis.traceDual_repr_apply,Algebra.traceForm_apply,Algebra.smul_def,map_mul (σᵥ)]
  simp

theorem trace_contraction (z : F) (x : Kᵥ) :
    ∑ j, ((Algebra.trace ℚ F (z * b j) : ℚ) : Pᵥ) * v.traceCoordinates b x j =
      v.localTrace (σᵥ z * x) := by
  conv_rhs => rw [← v.expand_dual b z,Finset.sum_mul,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc,v.local_smul,mul_comm _ x]
  rfl

def traceEntry (d : F) (j l : J) : Pᵥ :=
  ((Algebra.trace ℚ F (d * b j * b l) : ℚ) : Pᵥ)

theorem trace_product (d : F) (x y : Kᵥ) :
    ∑ j, ∑ l, v.traceEntry b d j l * (v.traceCoordinates b x j * v.traceCoordinates b y l) =
      v.localTrace (σᵥ d * x * y) := by
  calc
    _ = ∑ j, v.traceCoordinates b x j * v.localTrace (σᵥ (d * b j) * y) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← v.trace_contraction b,Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => mul_left_comm _ _ _
    _ = v.localTrace (σᵥ d * x * y) := by
      conv_rhs => rw [← v.local_sum b x,Finset.mul_sum,Finset.sum_mul,map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← v.local_smul,map_mul (σᵥ)]
      congr 1
      ring

end OddPlace

end
end ACSP.Arithmetic.HamiltonSplit

