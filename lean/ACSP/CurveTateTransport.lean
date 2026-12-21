import ACSP.CurveSplitMatrices

/-! # Transporting the action on one elliptic curve to all odd places -/
namespace ACSP.Arithmetic.HamiltonSplit
open Hermitian Module Topology NumberField IsDedekindDomain Filter Inversion Sp Sp.Parameter
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
  OddPlace.prime_fact OddPlace.padicAlgebra OddPlace.scalar_continuous OddPlace.finite
open scoped Classical
variable {F J : Type} [Field F] [NumberField F] [Fintype J] [DecidableEq J]

open Matrix HamiltonCurve CurvePlane SplitUnitary
open scoped Quaternion
variable {k : Type} [Field k] [CharP k 2] {w : Omega k}
    {D : Type} [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D}
    {ha : B.a = -1} {hb : B.b = -1}

open LineTate Hermitian.QuaternionModel
open scoped Matrix
variable (ha : B.a = -1) (hb : B.b = -1) (v : OddPlace F)
local notation "Kᵥ" => FieldAt v
local notation "Oᵥ" => ringAt v
local notation "σᵥ" => algebraMap F (FieldAt v)
namespace PrimeTate
attribute [local instance] CurvePlane.ring_local


theorem fits (T : PrimeTate w v.p) : Nonempty (Fits ha hb v T) := by
  let f := algebraMap ℚ_[v.p] Kᵥ
  have m : RowPair.Integral (Oᵥ) (f.mapMatrix T.M) :=
    fun i j => v.base_mem _ (T.preserves T.left i j)
  have n : RowPair.Integral (Oᵥ) (f.mapMatrix T.N) :=
    fun i j => v.base_mem _ (T.preserves T.right i j)
  obtain ⟨C,c,a,b⟩ := RowPair.transform (Oᵥ) (two_unit v)
    (matrix_relations ha hb v) (T.relations.map f)
    (matrix_integral ha hb v qi) (matrix_integral ha hb v qj) m n
  exact ⟨C,c,a,b⟩

def transport (T : CurveTates w) {b : Basis J ℚ F} (U : OddPlace.IntegerBasis b)
    (H : TorsionBound k) : PlaneTate ha hb b w :=
  plane T (fun t => (fits ha hb t (T t.p t.odd)).some) U H

end PrimeTate

end
end ACSP.Arithmetic.HamiltonSplit

