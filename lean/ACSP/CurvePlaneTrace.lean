import ACSP.CurveAlternatingBase
import ACSP.CurveTraceForm

/-! # The Weil form of the power with its rational trace matrix -/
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


theorem base_outside : ∃ z : Pᵥ, z ∉ PadicInt.subring v.p := by
  have nz : (v.p : Pᵥ) ≠ 0 := Nat.cast_ne_zero.mpr v.prime.ne_zero
  refine ⟨(v.p : Pᵥ)⁻¹,fun h => ?_⟩
  have h' : ‖(v.p : Pᵥ)⁻¹‖ ≤ 1 := h
  rw [norm_inv,inv_le_one₀ (norm_pos_iff.mpr nz)] at h'
  exact (Padic.norm_p_lt_one (p := v.p)).not_ge h'

def onPlane (A : PlaneForm (PadicInt.subring v.p)) : PlaneForm (ringAt v) :=
  A.extend v.base_outside (ιᵥ) v.base_mem

def inBasis (x : Fin 2 → Kᵥ) (j : J) : Fin 2 → Pᵥ :=
  v.rowTrace (σᵥ (b.traceDual j) • x)

theorem inBasis_eq (x : Fin 2 → Kᵥ) (j : J) (i : Fin 2) :
    v.inBasis b x j i = v.traceCoordinates b (x i) j := by
  change v.localTrace (σᵥ (b.traceDual j)*x i) = _
  rw [mul_comm]
  rfl

def powerForm (A : PlaneForm (PadicInt.subring v.p)) (d : F) (x y : Fin 2 → Kᵥ) : Pᵥ :=
  ∑ j, ∑ l, v.traceEntry b d j l * A.form (v.inBasis b x j) (v.inBasis b y l)

theorem powerForm_trace (A : PlaneForm (PadicInt.subring v.p)) (d : F) (x y : Fin 2 → Kᵥ) :
    v.powerForm b A d x y =
      v.localTrace (σᵥ d * (v.onPlane A).form x y) := by
  let a := A.form ![1,0] ![0,1]
  have val : (v.onPlane A).form ![1,0] ![0,1] = ιᵥ a := by
    have e := A.extend_eq v.base_outside (ιᵥ) v.base_mem ![1,0] ![0,1]
    have z : (ιᵥ) ∘ ![1,0] = ![1,0] := by ext i; fin_cases i <;> simp
    have o : (ιᵥ) ∘ ![0,1] = ![0,1] := by ext i; fin_cases i <;> simp
    rw [z,o] at e
    exact e
  calc
    _ = a * (v.localTrace (σᵥ d * x 0 * y 1) - v.localTrace (σᵥ d * x 1 * y 0)) := by
      rw [← v.trace_product b,← v.trace_product b,← Finset.sum_sub_distrib,Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_sub_distrib,Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [A.coordinates]
      simp only [inBasis_eq]
      unfold a
      ring
    _ = _ := by
      rw [(v.onPlane A).coordinates,val,← map_sub,← v.local_smul]
      congr 1
      ring

end OddPlace

end
end ACSP.Arithmetic.HamiltonSplit

