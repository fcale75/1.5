import ACSP.TraceBasisKernel

/-! # The local maps from the Tate module of a single elliptic curve -/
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


/-- In a basis of the Tate module, with row vectors. -/
structure PrimeTate (w : Omega k) (p : ℕ) [Fact p.Prime] where
  point : (Fin 2 → ℚ_[p]) →+ Points k
  kernel : ∀ y, point y = 0 ↔ ∀ i, y i ∈ PadicInt.subring p
  M : Two ℚ_[p]
  N : Two ℚ_[p]
  left : ∀ y, w.left.endomorphism (point y) = point (y ᵥ* M)
  right : ∀ y, w.right.endomorphism (point y) = point (y ᵥ* N)

abbrev CurveTates (w : Omega k) :=
  ∀ (p : ℕ) [Fact p.Prime], Odd p → PrimeTate w p

namespace PrimeTate

structure Fits (ha : B.a = -1) (hb : B.b = -1) (v : OddPlace F) (T : PrimeTate w v.p) where
  transform : (Fin 2 → FieldAt v) ≃ₗ[FieldAt v] (Fin 2 → FieldAt v)
  integral : ∀ y, (∀ i, transform y i ∈ ringAt v) ↔ ∀ i, y i ∈ ringAt v
  left : ∀ y, transform (y ᵥ* CurvePlane.matrix ha hb v LineTate.qi) =
    transform y ᵥ* T.M.map (algebraMap ℚ_[v.p] (FieldAt v))
  right : ∀ y, transform (y ᵥ* CurvePlane.matrix ha hb v LineTate.qj) =
    transform y ᵥ* T.N.map (algebraMap ℚ_[v.p] (FieldAt v))

variable (T : CurveTates w) (C : ∀ v : OddPlace F, Fits ha hb v (T v.p v.odd))

def evaluate (v : OddPlace F) : (Fin 2 → FieldAt v) →+ Points k :=
  (T v.p v.odd).point.comp (v.rowTrace.comp (C v).transform.toLinearMap.toAddMonoidHom)

theorem plane_kernel {b : Basis J ℚ F} (U : OddPlace.IntegerBasis b) :
    IntegralKernel b (evaluate T C) := by
  intro v y
  rw [funext_iff,← (C v).integral,← U.row_test]
  apply forall_congr'
  intro j
  change (T v.p v.odd).point (v.rowTrace ((C v).transform
    (algebraMap F (FieldAt v) (b.traceDual j) • y))) = 0 ↔ _
  rw [PrimeTate.kernel,map_smul]

def plane {b : Basis J ℚ F} (U : OddPlace.IntegerBasis b) (H : TorsionBound k) :
    PlaneTate ha hb b w where
  stable := U.stable
  bound := H
  eval := evaluate T C
  kernel := plane_kernel T C U
  left := by
    intro v y
    simp only [evaluate,AddMonoidHom.comp_apply,LinearMap.toAddMonoidHom_coe,
      LinearEquiv.coe_coe,(C v).left,OddPlace.rowTrace_mul,PrimeTate.left]
  right := by
    intro v y
    simp only [evaluate,AddMonoidHom.comp_apply,LinearMap.toAddMonoidHom_coe,
      LinearEquiv.coe_coe,(C v).right,OddPlace.rowTrace_mul,PrimeTate.right]

end PrimeTate


end
end ACSP.Arithmetic.HamiltonSplit

