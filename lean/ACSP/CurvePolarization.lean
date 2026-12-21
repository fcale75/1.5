import ACSP.CurveWeightedForm
import ACSP.CurvePlaneTrace

/-! # Converting the original trace matrix of the polarization to symplectic coordinates -/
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

open Hermitian.QuaternionModel
variable {I : Type} [Fintype I] [DecidableEq I] (d : I → Fˣ) (v : OddPlace F)
local notation "Kᵥ" => FieldAt v
local notation "Oᵥ" => ringAt v
local notation "dᵥ" => localDiagonal d (algebraMap F (FieldAt v))
local notation "βᵥ" => Units.val (OddPlace.idele F (Subtype.val v))
local notation "Pᵥ" => ℚ_[OddPlace.p v]
namespace PrimeTate
variable (b : Basis J ℚ F) {T : PrimeTate w v.p} (C : Fits ha hb v T)
    (A : PlaneForm (PadicInt.subring v.p))


def original (x y : Vec I Kᵥ) : Pᵥ :=
  ∑ i, v.powerForm b A (d i).val
    (C.transform (PlaneForm.localVector d v i x))
    (C.transform (PlaneForm.localVector d v i y))

def transformed : PlaneForm (ringAt v) :=
  (v.onPlane A).pull C.transform C.integral

omit [DecidableEq I] in
theorem original_trace (x y : Vec I Kᵥ) :
    original d v b C A x y = v.localTrace (PlaneForm.weighted d v (transformed v C A) x y) := by
  unfold original PlaneForm.weighted
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => v.powerForm_trace b A (d i).val _ _

theorem original_character [IsAlgClosed k] :
    ∃ u : (ringAt v)ˣ, ∀ (j : OddIndex) (e : ℕ) (x y : Vec I Kᵥ),
      rationalCharacter v.p (v.nonzero k)
        ((j.n : Pᵥ)^2 * 2^e * original d v b C A x y) =
      v.adjusted k e u (.ofAdd ((j.n : Kᵥ)^2 * Sp.form y x)) := by
  obtain ⟨u,eq⟩ := PlaneForm.weighted_factor d v (transformed v C A)
  refine ⟨u,fun j e x y => ?_⟩
  rw [original_trace,eq,v.adjusted_apply,← v.local_smul]
  simp only [map_mul (algebraMap ℚ_[v.p] Kᵥ),map_pow,map_natCast,map_ofNat]
  congr 2
  ring

end PrimeTate

end
end ACSP.Arithmetic.HamiltonSplit

