import ACSP.ProjectivePlane
import ACSP.QuaternionicACSP
import ACSP.RationalACSP

/-! # Theorem B using only projective compatibility at the odd ramified prime -/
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
    (sig : Signature H σ e a) (dim : 3 + m = finrank D W)

local notation "N" => FiniteIsometries.groups B (sig.diagonal m)
local notation "T" => FiniteIsometries.factors B (sig.diagonal m)
local notation "S" => FiniteIsometries.factors B (sig.diagonal m ∘ Sum.inl)
local notation "u" => FiniteIsometries.standard B (sig.diagonal m)
local notation "s" => FiniteIsometries.standard B (sig.diagonal m ∘ Sum.inl)


local notation "Q" => IsometryFactors.actions (FiniteIsometries.factors B
  (sig.diagonal m ∘ Sum.inl)) (FiniteIsometries.standard B (sig.diagonal m ∘ Sum.inl))

local instance : Fact (∀ r : F, r ^ 2 ≠ B.a + 0*r) := B.field_condition

variable (hd : B.definite)
    (cft : FiniteIdeles.ClassFieldTheory (FiniteIdeles.arithmeticPrimes F))
local notation "norms" => QuadraticForms.reduced_norm F
local notation "Z₁" => FiniteQuaternions.algebras B (PositiveNorms.model norms hd σ)
  (FiniteQuaternions.ordinary B)

set_option maxHeartbeats 3200000 in
/-- A single odd division place suffices. This proof makes no assumption
about the stabilizer or the comparison of invariants above two. -/
theorem odd_projective_dichotomy
    (r : RamifiedPrime B)
    (higher : ∀ v, InvertedAt ((T).diagonal u) v)
    (higherPlane : ∀ v, InvertedAt ((S).diagonal s) v)
    (surfaces : Picard.SurfaceVanishing B.a σ)
    (forms : PlaneCoordinates.OddProjective r.model Z₁ ((S).actions s) ((S).plane_standard s)
      (FiniteIdeles.arithmeticPrimes F) cft)
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H)) :
    let ρ := isometryDiagonal sig (PositiveNorms.model norms hd σ) dim
    AbelianDichotomy ((T).diagonal u) (congruence ρ U cp).ker := by
  let norm := PositiveNorms.model norms hd σ
  have neg : σ (sig.diagonal m (Sum.inl 0)).val < 0 := sig.2.1
  have pos : 0 < σ (sig.diagonal m (Sum.inl 1)).val := by
    change 0 < σ 1
    rw [map_one]
    exact zero_lt_one
  have ar := FiniteIsometries.rational_perfect (d := sig.diagonal m)
    (i := Sum.inl 0) (j := Sum.inl 1) hd norms (by simp; omega) neg pos higher
  have surf := AmbientPlane.LocalActions.surfaces ((S).plane_standard s)
    ((surfaces.unitary (fun ν => (hd ν).1)).for_form hd sig norm dim)
  have primes := FiniteIdeles.Progression.primes_arithmetic (F := F) FiniteIdeles.prime_progressions
  have fm := (forms.parameters primes hd norm).forms hd norm
  exact odd_dichotomy sig norm dim hd r ar higherPlane fm surf U cp

open FiniteIdeles
local notation "C" => arithmeticPrimes F

variable [Subsingleton (F →+* ℝ)]
local notation "norm₀" => normForms_of_one_place σ (And.left (hd σ))

set_option maxHeartbeats 2200000 in
theorem rational_projective_dichotomy (nh : ¬ Hamilton F D)
    (higher : ∀ v, InvertedAt ((T).diagonal u) v)
    (higherPlane : ∀ v, InvertedAt ((S).diagonal s) v)
    (forms : PlaneCoordinates.OddProjective (rationalPrime σ hd nh).model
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

end
end ACSP.Arithmetic
