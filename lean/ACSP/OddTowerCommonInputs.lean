import ACSP.OddTowerParity
import ACSP.OddTowerSection
import ACSP.HurwitzExactBinary

/-! # Section 4 and the two Hurwitz towers with the hypotheses of Theorem B -/
namespace ACSP.Arithmetic.FiniteIsometries
open Hermitian Hermitian.QuaternionModel NumberField IsDedekindDomain HeightOneSpectrum
open Topology Filter HamiltonSplit Sp
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D]
    [StarRing D] [Algebra F D] {B : QuaternionModel F D}
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
open Kernel OddDivision
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
variable [IsTotallyReal F] {d : Fin 3 ⊕ I → Fˣ}
    {σ : F →+* ℝ} {L : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {P : LocalGroups.LocalNorms (F := F) L} {A : LocalAlgebras B P}


open Sp.Parameter.Depth
set_option maxHeartbeats 5600000 in
theorem odd_towers_from_parity (ha : B.a = -1) (hb : B.b = -1)
    (neg : σ (d (.inl 0)).val < 0)
    (other : ∀ ν : F →+* ℝ, ν ≠ σ → 0 < ν (d (.inl 0)).val)
    (pos : ∀ i, i ≠ .inl 0 → d i = 1)
    (central : TheoremB.arithmeticC F) (spectral : TheoremB.spectralInputs F)
    (parity : TheoremB.ParityInputs F) (v : OddPlace F) :
    ∃ (c : Integral B v.val) (ψ : FieldAt v → (Coeff 2)ˣ)
      (base : Sp.Parameter.Base (ringAt v) ψ) (a : Bool × Bool → (FieldAt v)ˣ),
      PlaneTest.Represents a ∧ fourSummands d v c base a ∧ awayCounts d v c := by
  have : CharZero D := (RingHom.charZero_iff (algebraMap F D).injective).mp inferInstance
  have hd : B.definite := fun τ => by rw [ha,hb,map_neg,map_one]; constructor <;> norm_num
  have law := PositiveNorms.model (QuadraticForms.reduced_norm F) hd σ
  exact odd_embedding_and_counts ha hb neg other pos central spectral
    (parity.odd_transfer hd (TheoremB.split_odd_hamilton ha hb) law) v

end
end ACSP.Arithmetic.FiniteIsometries

namespace ACSP.Hurwitz.Arithmetic.LocalOrder
open ACSP.Arithmetic Sp Multiplier Words FiniteModel LevelSpace

set_option maxHeartbeats 3500000 in
theorem hurwitz_from_parity (central : TheoremB.arithmeticC ℚ)
    (spectral : TheoremB.spectralInputs ℚ) (parity : TheoremB.ParityInputs ℚ)
    (cover : HoroballCover) (j : ℕ) (pos : 0 < j) :
    binaryRank (gamma (3^j)) = 28 * 27^(j-1) ∧
    binaryRank (gamma (5^j)) = 126 * 125^(j-1) + 2 := by
  have sp : hamilton.splitAway := TheoremB.split_odd_hamilton rfl rfl
  exact hurwitz_towers central spectral (parity.odd_transfer hamilton_definite sp hamilton_norms)
    cover j pos

end ACSP.Hurwitz.Arithmetic.LocalOrder
