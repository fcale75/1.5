import ACSP.DihedralCompletedTrace
import ACSP.DihedralLocalDifference
import ACSP.PlaneChart

/-! # The trace difference in a split chart -/
namespace ACSP.Arithmetic.Dihedral
open NumberField IsDedekindDomain Topology Hermitian Hermitian.QuaternionModel
open scoped NumberField.AdeleRing TensorProduct
noncomputable section

open Hermitian.ScalarPoints.Equations AmbientPlane.LocalActions Module
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable {F E I : Type} [Field F] [NumberField F] [DivisionRing E] [StarRing E]
    [Algebra F E] [Fintype I] (B : QuaternionModel F E) (d : I → Fˣ)
set_option maxHeartbeats 1100000

variable {D J : Type} [DivisionRing D] [StarRing D] [Algebra ℚ D] [Fintype J]
    [DecidableEq I] [DecidableEq J] (R : QuaternionModel ℚ D) (a : J → ℚˣ)
    (u : (J → D) →+ (I → E)) (v : (I → E) →+ (J → D))
open FiniteIsometries

open Hermitian.ScalarPoints.Equations
local notation "G" => groups B d
local notation "A" => groups R a
set_option maxHeartbeats 1400000

open Picard.Sim.Away.Local Hermitian.Trace
open Sp
variable {t : ℕ} [Fact t.Prime]

set_option maxHeartbeats 1800000 in
theorem chart_trace (x : Place B ℚ_[t]) (g : GroupSp I ℚ_[t]) :
    g.val.trace = 2 * x.field (realTrace (coords B d x.prime ((factors B d).chart x g))) := by
  rw [x.completed_trace,realTrace,map_sum]
  congr 1

theorem chart_difference (x : Place B ℚ_[t]) (y : (G).G x.prime) :
    let g := ((factors B d).chart x).symm y
    g.val.trace - (1 : GroupSp I ℚ_[t]).val.trace = 2 * x.field (traceDifference B d x.prime y) := by
  intro g
  rw [chart_trace B d x g,chart_trace B d x 1,map_one]
  have e : (factors B d).chart x g = y :=
    ContinuousMulEquiv.apply_symm_apply _ _
  rw [e,← mul_sub,← map_sub]
  exact congrArg (fun z => 2 * x.field z)
    (map_sub (realTraceMap I (x.prime.adicCompletion F)) (coords B d x.prime y)
      (coords B d x.prime 1)).symm

theorem rational_under (x : Place B ℚ_[t]) (y : Place R ℚ_[t]) :
    x.prime.under (𝓞 ℚ) = y.prime := by
  rw [show x.prime.under (𝓞 ℚ) = _ from under_padic x.σ]
  have e : y.σ = algebraMap ℚ ℚ_[t] := Subsingleton.elim _ _
  exact congrArg Auxiliary.EmbeddingPrime.place e.symm

theorem compatible_fields (x : Place B ℚ_[t]) (y : Place R ℚ_[t]) (z : 𝔸ᶠ[ℚ]) :
    x.field (liftScalar x.prime (evalAt (x.prime.under (𝓞 ℚ)) z)) =
      y.field (evalAt y.prime z) := by
  have aux (p q : HeightOneSpectrum (𝓞 ℚ)) (eq : p = q)
      (f : p.adicCompletion ℚ →+* ℚ_[t]) (g : q.adicCompletion ℚ →+* ℚ_[t])
      (cf : Continuous f) (cg : Continuous g) : f (evalAt p z) = g (evalAt q z) := by
    subst q
    exact congrFun ((p.denseRange_algebraMap ℚ).equalizer cf cg (by funext a; simp)) _
  exact aux _ _ (rational_under B R x y)
    (x.field.toRingHom.comp (liftScalar x.prime)) y.field.toRingHom
    (x.field_ct.comp (PrimeTopology.extend_under (K := ℚ) x.prime).choose_spec.1) y.field_ct

end
end ACSP.Arithmetic.Dihedral
