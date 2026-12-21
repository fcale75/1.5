import ACSP.RealFrameSignature
import ACSP.QuaternionicCuspidal
import ACSP.AdelicCountable

/-! # The quaternionic cases of Theorem B from the all-place metaplectic kernel -/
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

set_option maxHeartbeats 2800000 in
omit [CharZero D] in
theorem double_from_all_places
    (pr : Nonempty (MeasurableMeta (((T).diagonal u).prod
      (RealIsometries.diagonal B (sig.diagonal m))) ≃+ RootDual F))
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H)) :
    HasDoubleClass (isometryDiagonal sig (PositiveNorms.model norms hd σ) dim) := by
  apply (double_in_coordinates ((T).diagonal u)
    (sig.coordinates (PositiveNorms.model norms hd σ) dim).symm).mpr
  have sc := RealIsometries.signature_simply sig hd m
  have lc (τ : F →+* ℝ) : LocallyPathConnectedSpace (RealIsometries.points B (sig.diagonal m) τ) :=
    IsometryPath.locally_connected (B.localModel τ) (localDiagonal (sig.diagonal m) τ)
  have size := RealIsometries.metaplectic B (sig.diagonal m) sc lc pr U cp
  obtain ⟨z,ne,_⟩ := (Nat.card_eq_two_iff' 0).mp size
  exact ⟨z,ne,killed_by_two size z⟩

set_option maxHeartbeats 3600000 in
theorem odd_cuspidal_all_places
    (r : RamifiedPrime B)
    (higher : ∀ v, InvertedAt ((T).diagonal u) v)
    (higherPlane : ∀ v, InvertedAt ((S).diagonal s) v)
    (surfaces : Picard.SurfaceVanishing B.a σ)
    (forms : PlaneCoordinates.OddCuspidal r.model Z₁ ((S).actions s) ((S).plane_standard s))
    (pr : Nonempty (MeasurableMeta (((T).diagonal u).prod
      (RealIsometries.diagonal B (sig.diagonal m))) ≃+ RootDual F))
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H)) :
    let ρ := isometryDiagonal sig (PositiveNorms.model norms hd σ) dim
    Nonempty (Ab (congruence ρ U cp).ker ≃ₜ+ ZMod 2) ∧ Finite (Ab (congruence ρ U cp).ker) := by
  exact odd_cuspidal sig dim hd r higher higherPlane surfaces forms
    (double_from_all_places sig dim hd pr U cp) U cp

set_option maxHeartbeats 3200000 in
theorem quaternionic_cuspidal_all_places
    (nonHamilton : ¬ Hamilton F D)
    (higher : ∀ v, InvertedAt ((T).diagonal u) v)
    (higherPlane : ∀ v, InvertedAt ((S).diagonal s) v)
    (surfaces : Picard.SurfaceVanishing B.a σ)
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
  exact quaternionic_cuspidal sig dim hd nonHamilton higher higherPlane surfaces odd split
    (double_from_all_places sig dim hd pr U cp) U cp

end
end ACSP.Arithmetic
