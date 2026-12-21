import ACSP.AllPlacesACSP
import ACSP.FixedLocalization

/-! # Theorem B using localized vanishing on one fixed unitary surface -/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel
attribute [local instance] Regular.normed Regular.algebra Regular.complete Regular.conjugation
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


local instance : Fact (∀ r : F, r ^ 2 ≠ B.a + 0*r) := B.field_condition

variable (hd : B.definite)
local notation "norms" => QuadraticForms.reduced_norm F
local notation "Z₁" => FiniteQuaternions.algebras B (PositiveNorms.model norms hd σ)
  (FiniteQuaternions.ordinary B)

set_option maxHeartbeats 3600000 in
theorem odd_fixed_surface
    (r : RamifiedPrime B)
    (higher : ∀ v, InvertedAt ((T).diagonal u) v)
    (higherPlane : ∀ v, InvertedAt ((S).diagonal s) v)
    (surface : Picard.FixedLocalization B.a σ (Units.mk0 a sig.nonzero))
    (forms : PlaneCoordinates.OddCuspidal r.model Z₁ ((S).actions s) ((S).plane_standard s))
    (pr : Nonempty (MeasurableMeta (((T).diagonal u).prod
      (RealIsometries.diagonal B (sig.diagonal m))) ≃+ RootDual F))
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H)) :
    let ρ := isometryDiagonal sig (PositiveNorms.model norms hd σ) dim
    Nonempty (Ab (congruence ρ U cp).ker ≃ₜ+ ZMod 2) ∧ Finite (Ab (congruence ρ U cp).ker) := by
  have van := (surface.fixed sig.2.1 sig.other).unitary (fun ν => (hd ν).1)
  have h := odd_cuspidal_unitary sig dim hd r higher higherPlane van forms U cp
  have met := double_from_all_places sig dim hd pr U cp
  have cls := (double_in_coordinates ((T).diagonal u)
    (sig.coordinates (PositiveNorms.model norms hd σ) dim).symm).mp met
  exact ⟨h.iso.mpr cls,h.finite⟩

set_option maxHeartbeats 3200000 in
theorem quaternionic_fixed_surface
    (nonHamilton : ¬ Hamilton F D)
    (higher : ∀ v, InvertedAt ((T).diagonal u) v)
    (higherPlane : ∀ v, InvertedAt ((S).diagonal s) v)
    (surface : Picard.FixedLocalization B.a σ (Units.mk0 a sig.nonzero))
    (odd : Nonempty (RamifiedPrime B) →
      ∃ r : RamifiedPrime B,
        PlaneCoordinates.OddCuspidal r.model Z₁ ((S).actions s) ((S).plane_standard s))
    (split : B.splitAway →
      (∀ v, InvertedAt (((S).diagonal s).comp
        (B.stabilizer (sig.diagonal m ∘ Sum.inl)).subtype) v) ∧
      FiniteIsometries.SplitCuspidal (sig.diagonal m ∘ Sum.inl) Z₁)
    (pr : Nonempty (MeasurableMeta (((T).diagonal u).prod
      (RealIsometries.diagonal B (sig.diagonal m))) ≃+ RootDual F))
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H)) :
    let ρ := isometryDiagonal sig (PositiveNorms.model norms hd σ) dim
    Nonempty (Ab (congruence ρ U cp).ker ≃ₜ+ ZMod 2) ∧ Finite (Ab (congruence ρ U cp).ker) := by
  have van := (surface.fixed sig.2.1 sig.other).unitary (fun ν => (hd ν).1)
  have h : AbelianDichotomy ((T).diagonal u)
      (congruence (isometryDiagonal sig (PositiveNorms.model norms hd σ) dim) U cp).ker := by
    refine quaternionic_of_unitary sig dim hd nonHamilton higher higherPlane van ?_ ?_ U cp
    · intro ram
      obtain ⟨r,h⟩ := odd ram
      exact ⟨r,_,h.forms⟩
    intro sp
    obtain ⟨smaller,parameters⟩ := split sp
    exact ⟨smaller,parameters.forms σ hd (PositiveNorms.model norms hd σ)⟩
  have met := double_from_all_places sig dim hd pr U cp
  have cls := (double_in_coordinates ((T).diagonal u)
    (sig.coordinates (PositiveNorms.model norms hd σ) dim).symm).mp met
  exact ⟨h.iso.mpr cls,h.finite⟩

end
end ACSP.Arithmetic
