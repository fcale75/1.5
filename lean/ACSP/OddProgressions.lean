import ACSP.PrimeProgressions
import ACSP.RationalSurface
import ACSP.SurfaceB

/-! # Theorem B at an odd ramified prime using primes in progressions -/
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
variable (dir : PrimeProgressions)
local notation "C" => Progression.primes dir F

set_option maxHeartbeats 2200000 in
theorem odd_progressions (norms : PositiveNorms F) (nh : ¬ Hamilton F D)
    (r : RamifiedPrime B) (cft : ClassFieldTheory C)
    (higher : ∀ v, InvertedAt ((T).diagonal u) v)
    (higherPlane : ∀ v, InvertedAt ((S).diagonal s) v)
    (forms : PlaneCoordinates.OddAttachments r.model
      (FiniteQuaternions.algebras B (norms.model hd σ) (FiniteQuaternions.ordinary B))
      ((S).actions s) ((S).plane_standard s) C cft)
    (surfaces : Picard.SurfaceVanishing B.a σ)
    (size : Nat.card (MeasurableMeta ((T).diagonal u)) = 2)
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H)) :
    let ρ := isometryDiagonal sig (norms.model hd σ) dim
    Nonempty (Ab (congruence ρ U cp).ker ≃ₜ+ ZMod 2) ∧ Finite (Ab (congruence ρ U cp).ker) := by
  exact surface_b_from_norms sig dim norms hd nh higher higherPlane surfaces
    (fun _ => ⟨r,_,forms.parameters (Progression.primes_arithmetic dir) hd (norms.model hd σ)⟩)
    (fun sp => (sp r.v r.odd r.division).elim) size U cp

variable [Subsingleton (F →+* ℝ)]
local notation "norm₀" => normForms_of_one_place σ (And.left (hd σ))

set_option maxHeartbeats 2200000 in
theorem rational_progressions (nh : ¬ Hamilton F D)
    (higher : ∀ v, HigherRankAt ((T).diagonal u) v)
    (higherPlane : ∀ v, HigherRankAt ((S).diagonal s) v)
    (forms : PlaneCoordinates.OddAttachments (rationalPrime σ hd nh).model
      (FiniteQuaternions.algebras B ((norm₀).ambient hd) (FiniteQuaternions.ordinary B))
      ((S).actions s) ((S).plane_standard s) C
      (FiniteIdeles.RationalPlace.reciprocity C (Progression.primes_arithmetic dir)))
    (surfaces : Picard.BallVanishing B.a)
    (size : Nat.card (MeasurableMeta ((T).diagonal u)) = 2)
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H)) :
    let ρ := isometryDiagonal sig ((norm₀).ambient hd) dim
    Nonempty (Ab (congruence ρ U cp).ker ≃ₜ+ ZMod 2) ∧ Finite (Ab (congruence ρ U cp).ker) := by
  obtain ⟨Y,h⟩ := surfaces.quotient B.a (fun ν => (hd ν).1)
  exact odd_quotient (rationalPrime σ hd nh) sig norm₀ hd dim higher higherPlane
    ((forms.parameters (Progression.primes_arithmetic dir) hd ((norm₀).ambient hd)).forms
      hd ((norm₀).ambient hd)) h size U cp

end
end ACSP.Arithmetic
