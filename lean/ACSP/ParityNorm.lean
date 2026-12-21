import ACSP.ParityApproximation

/-! # The global quadratic parameter and its determinant at every good place -/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel Picard Depth ClassSet
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
open Module SplitUnitary Sp.Line HamiltonSplit
open scoped Quaternion NumberField.AdeleRing
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ}
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {P : LocalGroups.LocalNorms (F := F) L} {J : LocalAlgebras B P}
    {r v : HeightOneSpectrum (𝓞 F)}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Kᵥ" => v.adicCompletion F
local notation "Oᵥ" => v.adicCompletionIntegers F
local notation "Dᵥ" => B.completed v
local notation "Kᵣ" => r.adicCompletion F
local notation "Dᵣ" => B.completed r
namespace FiniteIsometries
open AmbientPlane.LocalActions

def twistScalar (F : Type) [Field F] [NumberField F] (f : ℕ) : Fˣ :=
  Units.mk0 (-(2:F)^f) (neg_ne_zero.mpr (pow_ne_zero _ two_ne_zero))

def radicand (B : QuaternionModel F D) (f : ℕ) (β : Dˣ) : Fˣ :=
  twistScalar F f * B.normUnits β

theorem radicand_local (B : QuaternionModel F D) (r : Pl) (f : ℕ) (β : Dˣ) :
    algebraMap F (r.adicCompletion F) (radicand B f β).val =
      -((2 : r.adicCompletion F)^f * FiniteQuaternions.reduced B r
        (B.toLocal (algebraMap F (r.adicCompletion F)) β.val)) := by
  change algebraMap F (r.adicCompletion F) (-2^f * B.nrd β.val) = _
  rw [map_mul,map_neg,map_pow,map_ofNat,neg_mul,← FiniteQuaternions.rational B r β]
  rfl

theorem det_atMatrix (c : Integral B v) (β : Dˣ) :
    algebraMap F Kᵥ (B.nrd β.val) = (atMatrix c β.val).det := by
  have eq := congrArg c.δ (FiniteQuaternions.scalar B v
    (Units.map (B.toLocal (algebraMap F Kᵥ)).toMonoidHom β))
  rw [FiniteQuaternions.rational B v β,AlgEquiv.commutes,map_mul,c.adj,mul_adjugate,
      Algebra.algebraMap_eq_smul_one] at eq
  simpa using! congrArg (fun m : Two Kᵥ => m 0 0) eq

def splitNormAt (c : Integral B v) (h : r ≠ v) (f : ℕ) :
    Quadratic.SplitNorm (B.toLocal (algebraMap F Kᵣ)) (radicand B f) v.valuationOfNeZero where
  P := Kᵥ
  s := atMatrix c
  dense := dense_at_pair c h
  c := FiniteIdeles.localization v (twistScalar F f)
  π := (parityVal_one v).choose
  w := parityVal v
  one := (parityVal_one v).choose_spec
  compat β := by
    refine ⟨FiniteIdeles.localization v (radicand B f β),?_,(parityVal_local v _).symm⟩
    rw [radicand,map_mul,Units.val_mul,← det_atMatrix c β]
    rfl

theorem splitNorm_almost (B : QuaternionModel F D) (r : Pl) (f : ℕ) :
    ∀ᶠ v : Pl in cofinite,
      Nonempty (Quadratic.SplitNorm (B.toLocal (algebraMap F (r.adicCompletion F)))
        (radicand B f) v.valuationOfNeZero) := by
  filter_upwards [splittings B,eventually_cofinite_ne r] with v hv ne
  exact ⟨splitNormAt hv.some ne.symm f⟩

end FiniteIsometries
end
end ACSP.Arithmetic

