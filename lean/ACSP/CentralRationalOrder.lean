import ACSP.CentralOddOrder
import ACSP.AllPlacesACSP
import ACSP.RationalACSP

/-! # The non-Hamilton case over the rationals via centrality after inversion -/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
attribute [local instance] Regular.normed Regular.algebra Regular.complete Regular.conjugation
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


local instance : Fact (∀ r : F, r ^ 2 ≠ B.a + 0*r) := B.field_condition

variable (hd : B.definite)
open FiniteIdeles
local notation "C" => arithmeticPrimes F

variable [Subsingleton (F →+* ℝ)]
local notation "norm₀" => normForms_of_one_place σ (And.left (hd σ))

set_option maxHeartbeats 3600000 in
include dim in
theorem rational_central_vanishing (nh : ¬ Hamilton F D)
    (higher : ∀ v, CentralAway ((T).diagonal u) v)
    (higherPlane : ∀ v, CentralAway ((S).diagonal s) v)
    (forms : PlaneCoordinates.OddAttachments (rationalPrime σ hd nh).model
      (FiniteQuaternions.algebras B ((norm₀).ambient hd) (FiniteQuaternions.ordinary B))
      ((S).actions s) ((S).plane_standard s) C
      (FiniteIdeles.RationalPlace.reciprocity C (Progression.primes_arithmetic prime_progressions)))
    (surfaces : Picard.BallVanishing B.a)
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H)) :
    ∀ ℓ : ℕ, ℓ.Prime → ∃ (k : Type) (_ : Field k) (_ : CharP k ℓ),
      invariantCharacters ((T).diagonal u) U k := by
  have norm := (norm₀).ambient hd
  obtain ⟨Y,h⟩ := surfaces.quotient B.a (fun ν => (hd ν).1)
  have fm := (forms.parameters (Progression.primes_arithmetic prime_progressions) hd norm).forms hd norm
  have su : Picard.OneSurface B.a := (h.betti _).surface _
  exact odd_central_vanishing sig norm dim hd (rationalPrime σ hd nh)
    higher higherPlane fm
    (su.surfaces hd norm₀ (sig.plane norm dim) ((S).plane_standard s)) U cp

set_option maxHeartbeats 3600000 in
theorem rational_central_order (nh : ¬ Hamilton F D)
    (higher : ∀ v, CentralAway ((T).diagonal u) v)
    (higherPlane : ∀ v, CentralAway ((S).diagonal s) v)
    (forms : PlaneCoordinates.OddAttachments (rationalPrime σ hd nh).model
      (FiniteQuaternions.algebras B ((norm₀).ambient hd) (FiniteQuaternions.ordinary B))
      ((S).actions s) ((S).plane_standard s) C
      (FiniteIdeles.RationalPlace.reciprocity C (Progression.primes_arithmetic prime_progressions)))
    (surfaces : Picard.BallVanishing B.a)
    (pr : Nonempty (MeasurableMeta (((T).diagonal u).prod
      (RealIsometries.diagonal B (sig.diagonal m))) ≃+ RootDual F))
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H)) :
    let ρ := isometryDiagonal sig ((norm₀).ambient hd) dim
    Nonempty (Ab (congruence ρ U cp).ker ≃ₜ+ ZMod 2) ∧ Finite (Ab (congruence ρ U cp).ker) := by
  have norm := (norm₀).ambient hd
  have neg : σ (sig.diagonal m (Sum.inl 0)).val < 0 := sig.2.1
  have pos : 0 < σ (sig.diagonal m (Sum.inl 1)).val := by
    change 0 < σ 1
    rw [map_one]
    exact zero_lt_one
  have space := FiniteIsometries.opposite (d := sig.diagonal m)
    (i := Sum.inl 0) (j := Sum.inl 1) norm neg pos
  have : Group.IsPerfect (B.hermitian (sig.diagonal m)).group :=
    (B.isometry_normal _ (Isotropic.normal B _ space)).1
  have : SecondCountableTopology (N).H := FiniteIsometries.second B (sig.diagonal m) U cp
  have sc := RealIsometries.signature_simply sig hd m
  have lc (τ : F →+* ℝ) : LocallyPathConnectedSpace (RealIsometries.points B (sig.diagonal m) τ) :=
    IsometryPath.locally_connected (B.localModel τ) (localDiagonal (sig.diagonal m) τ)
  have size := RealIsometries.metaplectic B (sig.diagonal m) sc lc pr U cp
  have ambient := FiniteIsometries.strong_indefinite (d := sig.diagonal m)
    (i := Sum.inl 0) (j := Sum.inl 1) norm neg pos
  obtain ⟨_,_,_,_,_,_,iso⟩ := invariant_characters ((T).diagonal u) U cp ambient.dense size
  obtain ⟨j,_⟩ := iso (rational_central_vanishing sig dim hd nh higher higherPlane forms surfaces U cp)
  let e := (abEquiv (change_kernel ((T).diagonal u) U cp (sig.coordinates norm dim).symm).some).trans j
  exact ⟨⟨e⟩,Finite.of_injective e e.injective⟩

end
end ACSP.Arithmetic
