import ACSP.OddAbelianOrder

/-! # ACSP over the rationals without assuming a global metaplectic class -/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
noncomputable section

variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D]
    {B : QuaternionModel F D} [IsTotallyReal F]

open Module

variable {W : Type} [AddCommGroup W] [Module D W] [FiniteDimensional D W]
    {H : Form D W} {σ : F →+* ℝ} {e : W} {a : F} {m : ℕ}
    [CharZero D]
    (sig : Signature H σ e a) (hd : B.definite) (dim : 3 + m = finrank D W)

local notation "N" => FiniteIsometries.groups B (sig.diagonal m)
local notation "T" => FiniteIsometries.factors B (sig.diagonal m)
local notation "S" => FiniteIsometries.factors B (sig.diagonal m ∘ Sum.inl)
local notation "u" => FiniteIsometries.standard B (sig.diagonal m)
local notation "s" => FiniteIsometries.standard B (sig.diagonal m ∘ Sum.inl)

local instance : Fact (∀ r : F, r ^ 2 ≠ B.a + 0*r) := B.field_condition


open FiniteIdeles
local notation "C" => arithmeticPrimes F

variable [Subsingleton (F →+* ℝ)]
local notation "norm₀" => normForms_of_one_place σ (And.left (hd σ))

set_option maxHeartbeats 2200000 in
theorem rational_dichotomy (nh : ¬ Hamilton F D)
    (higher : ∀ v, InvertedAt ((T).diagonal u) v)
    (higherPlane : ∀ v, InvertedAt ((S).diagonal s) v)
    (forms : PlaneCoordinates.OddAttachments (rationalPrime σ hd nh).model
      (FiniteQuaternions.algebras B ((norm₀).ambient hd) (FiniteQuaternions.ordinary B))
      ((S).actions s) ((S).plane_standard s) C
      (FiniteIdeles.RationalPlace.reciprocity C (Progression.primes_arithmetic prime_progressions)))
    (surfaces : Picard.BallVanishing B.a)
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H)) :
    let ρ := isometryDiagonal sig ((norm₀).ambient hd) dim
    AbelianDichotomy ((T).diagonal u) (congruence ρ U cp).ker := by
  have norm := (norm₀).ambient hd
  have neg : σ (sig.diagonal m (Sum.inl 0)).val < 0 := sig.2.1
  have pos : 0 < σ (sig.diagonal m (Sum.inl 1)).val := by
    change 0 < σ 1
    rw [map_one]
    exact zero_lt_one
  have space := FiniteIsometries.opposite (d := sig.diagonal m)
    (i := Sum.inl 0) (j := Sum.inl 1) norm neg pos
  have full : PerfectAndInverted ((T).diagonal u) :=
    ⟨(B.isometry_normal (sig.diagonal m) (Isotropic.normal B _ space)).1,higher⟩
  obtain ⟨Y,h⟩ := surfaces.quotient B.a (fun ν => (hd ν).1)
  have fm := (forms.parameters (Progression.primes_arithmetic prime_progressions) hd norm).forms hd norm
  have su : Picard.OneSurface B.a := (h.betti _).surface _
  exact odd_dichotomy sig norm dim hd (rationalPrime σ hd nh) full higherPlane fm
    (su.surfaces hd norm₀ (sig.plane norm dim) ((S).plane_standard s)) U cp

set_option maxHeartbeats 2200000 in
theorem rational_acsp (nh : ¬ Hamilton F D)
    (higher : ∀ v, HigherRankAt ((T).diagonal u) v)
    (higherPlane : ∀ v, HigherRankAt ((S).diagonal s) v)
    (forms : PlaneCoordinates.OddAttachments (rationalPrime σ hd nh).model
      (FiniteQuaternions.algebras B ((norm₀).ambient hd) (FiniteQuaternions.ordinary B))
      ((S).actions s) ((S).plane_standard s) C
      (FiniteIdeles.RationalPlace.reciprocity C (Progression.primes_arithmetic prime_progressions)))
    (surfaces : Picard.BallVanishing B.a)
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H)) :
    let ρ := isometryDiagonal sig ((norm₀).ambient hd) dim
    Nat.card (Ab (congruence ρ U cp).ker) = Nat.card (MeasurableMeta ρ) ∧
      Nat.card (Ab (congruence ρ U cp).ker) ∣ 2 ∧ Finite (Ab (congruence ρ U cp).ker) := by
  have norm := (norm₀).ambient hd
  have neg : σ (sig.diagonal m (Sum.inl 0)).val < 0 := sig.2.1
  have pos : 0 < σ (sig.diagonal m (Sum.inl 1)).val := by
    change 0 < σ 1
    rw [map_one]
    exact zero_lt_one
  have space := FiniteIsometries.opposite (d := sig.diagonal m)
    (i := Sum.inl 0) (j := Sum.inl 1) norm neg pos
  have plane := FiniteIsometries.opposite (d := sig.diagonal m ∘ Sum.inl)
    (i := 0) (j := 1) norm neg pos
  have full := FiniteIsometries.arithmetic_of_isotropic space higher
  have three := FiniteIsometries.arithmetic_of_isotropic plane higherPlane
  have size := FiniteIsometries.metaplectic_divides B (sig.diagonal m) higher
    (Sp.RankOne.symplectic_bound _)
  have h := rational_dichotomy sig hd dim nh full.inverted three.inverted forms surfaces U cp
  exact ⟨(h.card_eq size).trans (order_in_coordinates ((T).diagonal u)
    (sig.coordinates norm dim).symm).symm,h.bound,h.finite⟩

end
end ACSP.Arithmetic
