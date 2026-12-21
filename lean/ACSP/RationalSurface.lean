import ACSP.OddSurface
import ACSP.RationalHamilton

/-! # Theorem B over the rationals outside Hamilton's algebra

The hypothesis on cuspidal forms is needed for just one ramified odd
prime. The existence of the prime follows from the pure norm form.
-/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
noncomputable section

variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D]
    {B : QuaternionModel F D} [IsTotallyReal F] [Subsingleton (F →+* ℝ)]

open Module

variable {W : Type} [AddCommGroup W] [Module D W] [FiniteDimensional D W]
    {H : Form D W} {σ : F →+* ℝ} {e : W} {a : F} {m : ℕ}
    [CharZero D]
    (sig : Signature H σ e a) (hd : B.definite) (dim : 3 + m = finrank D W)

local notation "norm₀" => normForms_of_one_place σ (And.left (hd σ))
local notation "N" => FiniteIsometries.groups B (sig.diagonal m)
local notation "T" => FiniteIsometries.factors B (sig.diagonal m)
local notation "S" => FiniteIsometries.factors B (sig.diagonal m ∘ Sum.inl)
local notation "u" => FiniteIsometries.standard B (sig.diagonal m)
local notation "s" => FiniteIsometries.standard B (sig.diagonal m ∘ Sum.inl)

local instance : Fact (∀ r : F, r ^ 2 ≠ B.a + 0*r) := B.field_condition

/-- Fix one of the odd primes supplied by the classification argument. -/
def rationalPrime (σ : F →+* ℝ) (hd : B.definite) (nh : ¬ Hamilton F D) : RamifiedPrime B :=
  Classical.choice (rational_ramified σ hd nh)

set_option maxHeartbeats 2200000 in
theorem rational_surface (nh : ¬ Hamilton F D)
    (ch : (Counting.byNorm F).Chebotarev FiniteIdeles.frobeniusAt)
    (higher : ∀ v, HigherRankAt ((T).diagonal u) v)
    (higherPlane : ∀ v, HigherRankAt ((S).diagonal s) v)
    (forms : PlaneCoordinates.OddAttachments (rationalPrime σ hd nh).model
      (FiniteQuaternions.algebras B ((norm₀).ambient hd) (FiniteQuaternions.ordinary B))
      ((S).actions s) ((S).plane_standard s) (FiniteIdeles.primes ch)
      (FiniteIdeles.RationalPlace.reciprocity (FiniteIdeles.primes ch) (FiniteIdeles.primes_arithmetic ch)))
    (surfaces : Picard.BallVanishing B.a)
    (size : Nat.card (MeasurableMeta ((T).diagonal u)) = 2)
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H)) :
    let ρ := isometryDiagonal sig ((norm₀).ambient hd) dim
    Nonempty (Ab (congruence ρ U cp).ker ≃ₜ+ ZMod 2) ∧ Finite (Ab (congruence ρ U cp).ker) := by
  exact odd_surface (rationalPrime σ hd nh) sig hd dim ch higher higherPlane forms surfaces size U cp

end
end ACSP.Arithmetic
