import ACSP.OddCuspidal
import ACSP.QuaternionicACSP

/-! # Theorem B at an odd division place with quadratic reciprocity proved -/
namespace ACSP.Kernel

theorem double_in_coordinates {R G L : Type} [Group R] [Group G] [Group L] [TopologicalSpace G]
    (ρ : R →* G) (e : L ≃* R) :
    HasDoubleClass (ρ.comp e.toMonoidHom) ↔ HasDoubleClass ρ := by
  let _ : MeasurableSpace G := borel G
  unfold HasDoubleClass MeasurableMeta BorelKernel borelBoundaries
  rw [borel_in_coordinates]

end ACSP.Kernel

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
local notation "norms" => QuadraticForms.reduced_norm F
local notation "Z₁" => FiniteQuaternions.algebras B (PositiveNorms.model norms hd σ)
  (FiniteQuaternions.ordinary B)

set_option maxHeartbeats 3200000 in
/-- A single odd division place suffices. This proof makes no assumption
about reciprocity, the stabilizer or the comparison of invariants above two. -/
theorem odd_cuspidal_unitary
    (r : RamifiedPrime B)
    (higher : ∀ v, InvertedAt ((T).diagonal u) v)
    (higherPlane : ∀ v, InvertedAt ((S).diagonal s) v)
    (surfaces : Picard.UnitaryVanishing B.a σ)
    (forms : PlaneCoordinates.OddCuspidal r.model Z₁ ((S).actions s) ((S).plane_standard s))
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
    (surfaces.for_form hd sig norm dim)
  have fm := forms.forms
  exact odd_dichotomy sig norm dim hd r ar higherPlane fm surf U cp

set_option maxHeartbeats 3200000 in
theorem odd_cuspidal_dichotomy
    (r : RamifiedPrime B)
    (higher : ∀ v, InvertedAt ((T).diagonal u) v)
    (higherPlane : ∀ v, InvertedAt ((S).diagonal s) v)
    (surfaces : Picard.SurfaceVanishing B.a σ)
    (forms : PlaneCoordinates.OddCuspidal r.model Z₁ ((S).actions s) ((S).plane_standard s))
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H)) :
    let ρ := isometryDiagonal sig (PositiveNorms.model norms hd σ) dim
    AbelianDichotomy ((T).diagonal u) (congruence ρ U cp).ker := by
  exact odd_cuspidal_unitary sig dim hd r higher higherPlane
    (surfaces.unitary (fun ν => (hd ν).1)) forms U cp

set_option maxHeartbeats 2600000 in
/-- Theorem B at an odd ramified place. For the lower bound it suffices that
the metaplectic kernel have a nonzero element of order two. -/
theorem odd_cuspidal
    (r : RamifiedPrime B)
    (higher : ∀ v, InvertedAt ((T).diagonal u) v)
    (higherPlane : ∀ v, InvertedAt ((S).diagonal s) v)
    (surfaces : Picard.SurfaceVanishing B.a σ)
    (forms : PlaneCoordinates.OddCuspidal r.model Z₁ ((S).actions s) ((S).plane_standard s))
    (met : HasDoubleClass (isometryDiagonal sig (PositiveNorms.model norms hd σ) dim))
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H)) :
    let ρ := isometryDiagonal sig (PositiveNorms.model norms hd σ) dim
    Nonempty (Ab (congruence ρ U cp).ker ≃ₜ+ ZMod 2) ∧ Finite (Ab (congruence ρ U cp).ker) := by
  have h := odd_cuspidal_dichotomy sig dim hd r higher higherPlane surfaces forms U cp
  have a := (double_in_coordinates ((T).diagonal u)
    (sig.coordinates (PositiveNorms.model norms hd σ) dim).symm).mp met
  exact ⟨h.iso.mpr a,h.finite⟩

end
end ACSP.Arithmetic
