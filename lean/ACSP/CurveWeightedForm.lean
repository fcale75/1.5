import ACSP.CurveAlternating
import ACSP.CurveTateTransport

/-! # The alternating form on the direct sum of the weighted planes -/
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


theorem OddPlace.outside : ∃ t : FieldAt v, t ∉ ringAt v := by
  have nz : (v.p : Kᵥ) ≠ 0 := Nat.cast_ne_zero.mpr v.prime.ne_zero
  refine ⟨(v.p : Kᵥ)⁻¹,fun h => ?_⟩
  have b : ‖(v.p : Kᵥ)⁻¹‖ ≤ 1 := Valued.toNormedField.norm_le_one_iff.mpr h
  rw [norm_inv,inv_le_one₀ (norm_pos_iff.mpr nz)] at b
  exact v.decay.not_ge b

namespace PlaneForm
variable (A : PlaneForm (ringAt v))

def localVector (i : I) (x : Vec I Kᵥ) :=
  entries v i (OddFamily.unscale (weights d) v x)

def weighted (x y : Vec I Kᵥ) : Kᵥ :=
  ∑ i, ((dᵥ) i).val * A.form (localVector d v i x) (localVector d v i y)

omit [Fintype I] [DecidableEq I] in
theorem summand {u : (ringAt v)ˣ}
    (eq : ∀ x y, A.form x y = u.val.val * (x 0 * y 1 - x 1 * y 0))
    (x y : Vec I Kᵥ) (i : I) :
    ((dᵥ) i).val * A.form (localVector d v i x) (localVector d v i y) =
      βᵥ * (u.val.val * (- (y (.inl i) * x (.inr i)) + y (.inr i) * x (.inl i))) := by
  rw [eq]
  let t := (dᵥ) i
  change t.val * (u.val.val * (βᵥ * x (.inl i) * (t.inv * y (.inr i)) -
    t.inv * x (.inr i) * (βᵥ * y (.inl i)))) = _
  linear_combination (βᵥ * u.val.val * (x (.inl i) * y (.inr i) -
    x (.inr i) * y (.inl i))) * t.val_inv

theorem weighted_factor :
    ∃ u : (ringAt v)ˣ, ∀ x y : Vec I Kᵥ,
      weighted d v A x y = βᵥ * (u.val.val * Sp.form y x) := by
  obtain ⟨u,eq⟩ := A.factor v.outside
  refine ⟨u,fun x y => ?_⟩
  unfold weighted
  simp_rw [summand d v A eq]
  obtain ⟨a,b,rfl⟩ := Sp.split x
  obtain ⟨c,e,rfl⟩ := Sp.split y
  rw [Sp.form_pair]
  simp only [dotProduct,← Finset.sum_neg_distrib,← Finset.sum_add_distrib,
    Finset.mul_sum,Sum.elim_inl,Sum.elim_inr]

end PlaneForm


end
end ACSP.Arithmetic.HamiltonSplit

