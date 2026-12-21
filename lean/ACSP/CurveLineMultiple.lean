import ACSP.CurveLineAction

/-! # Divisibility in the source removes the choice of multiple -/
namespace ACSP.Arithmetic.HamiltonSplit
open Hermitian Hermitian.QuaternionModel Hermitian.QuaternionModel.Hamilton Module Topology
open NumberField IsDedekindDomain Filter Inversion.Integrality
open scoped Quaternion Matrix
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper

variable {F D I J : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {B : QuaternionModel F D} {d : I → Fˣ}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "δ" => FiniteIsometries.diagonal B d
local notation "Mat" => Matrix (I × J) (I × J) Rational
local notation "G" => Form.group (hermitian d B)
open SplitUnitary Inversion HamiltonCurve Sp Sp.Parameter Matrix
open scoped Classical
variable {k X : Type} [Field k] [CharP k 2] [AddCommGroup X]
    {S : Choices B d} {T₀ : TatePower F I k J} {w : Omega k}
    {ρ : (B.hermitian d).group →* Matrix J J Rational}

variable (S : Choices B d) (v : OddPlace F)
local notation "Kᵥ" => FieldAt v
local notation "σᵥ" => algebraMap F (FieldAt v)
local notation "Cᵥ" => B.localModel (algebraMap F (FieldAt v))
local notation "Dᵥ" => B.completed v.val
local notation "dᵥ" => localDiagonal d (algebraMap F (FieldAt v))

variable {T : TatePower F I k (I × J)} (b : Basis J ℚ F)

namespace LineTate
variable (ha : B.a = -1) (hb : B.b = -1)

variable (B) (w : Omega k)
    (L : ∀ v : OddPlace F, B.completed v.val →+ (J → Points k))
variable {B b w L} {s t : D}


/-- The points can have torsion, so divide the vector before comparing. -/
theorem Matches.compatible (h : Matches B b w L t) (n : ℕ) (u : Matrix J J ℍ[ℤ])
    (e : integerMatrix J u = n • singleMatrix B b t) (y : Dᵥ) :
    w.powerAction J u (L v y) = L v (n • (y * B.toLocal σᵥ t)) := by
  obtain ⟨m,hm,z,hz,pz⟩ := h
  have eq : m • u = n • z := by
    apply matrix_injective
    rw [map_nsmul,map_nsmul,e,hz,smul_comm]
  obtain ⟨x,rfl⟩ : ∃ x : Dᵥ, m • x = y := by
    exact ⟨(m : Kᵥ)⁻¹ • y,by
      rw [← Nat.cast_smul_eq_nsmul Kᵥ,smul_inv_smul₀ (Nat.cast_ne_zero.mpr hm)]⟩
  have eq' := congrArg (fun a => w.powerAction J a (L v x)) eq
  simp only [map_nsmul] at eq'
  change m • w.powerAction J u (L v x) = n • w.powerAction J z (L v x) at eq'
  rw [map_nsmul,map_nsmul,eq',pz,smul_mul_assoc,← map_nsmul]

include ha hb in
theorem all_matches (h : ∀ r, Matches B b w L (Hamilton.extend ha hb r))
    (e : ∀ j, Matches B b w L (algebraMap F D (b j))) (t : D) : Matches B b w L t := by
  rw [← Hamilton.expand ha hb b t]
  induction (Finset.univ : Finset J) using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact matches_zero _ _ _ _
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact Matches.add (Matches.mul ha hb (h _) (e i)) ih

end LineTate

end
end ACSP.Arithmetic.HamiltonSplit

