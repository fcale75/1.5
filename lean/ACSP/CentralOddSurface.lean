import ACSP.CentralOddOrder
import ACSP.ZetaGalois

/-!
# Theorem B at odd ramification via centrality of the enlarged kernels

The all-adelic metaplectic calculation is used only for the order of the
abelianization.
-/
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

set_option maxHeartbeats 950000 in
theorem odd_central_cuspidal
    (r : RamifiedPrime B)
    (perf : Group.IsPerfect (B.hermitian (sig.diagonal m)).group)
    (higher : ∀ v, CentralAway ((T).diagonal u) v)
    (higherPlane : ∀ v, CentralAway ((S).diagonal s) v)
    (surface : Picard.FixedLocalization B.a σ (Units.mk0 a sig.nonzero))
    (forms : PlaneCoordinates.OddCuspidal r.model Z₁ ((S).actions s) ((S).plane_standard s))
    (pr : Nonempty (MeasurableMeta (((T).diagonal u).prod
      (RealIsometries.diagonal B (sig.diagonal m))) ≃+ RootDual F))
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H)) :
    let ρ := isometryDiagonal sig (PositiveNorms.model norms hd σ) dim
    Nonempty (Ab (congruence ρ U cp).ker ≃ₜ+ ZMod 2) ∧ Finite (Ab (congruence ρ U cp).ker) := by
  have fm := forms.forms
  have van := (surface.fixed sig.2.1 sig.other).unitary (fun ν => (hd ν).1)
  have surf := AmbientPlane.LocalActions.surfaces ((S).plane_standard s)
    (van.for_form hd sig (PositiveNorms.model norms hd σ) dim)
  have sc := RealIsometries.signature_simply sig hd m
  have lc (τ : F →+* ℝ) : LocallyPathConnectedSpace (RealIsometries.points B (sig.diagonal m) τ) :=
    IsometryPath.locally_connected (B.localModel τ) (localDiagonal (sig.diagonal m) τ)
  have size := RealIsometries.metaplectic B (sig.diagonal m) sc lc pr U cp
  exact odd_central_order sig (PositiveNorms.model norms hd σ) dim hd r perf higher higherPlane fm surf size U cp

set_option maxHeartbeats 1500000 in
theorem odd_central_surface
    (r : RamifiedPrime B)
    (perf : Group.IsPerfect (B.hermitian (sig.diagonal m)).group)
    (higher : ∀ v, CentralAway ((T).diagonal u) v)
    (higherPlane : ∀ v, CentralAway ((S).diagonal s) v)
    (surface : Picard.FixedLocalization B.a σ (Units.mk0 a sig.nonzero))
    (forms : LocalGroups.ZetaGalois (alg := r.completion.algebra) (Z₁).points
      (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units r.completion.model)
    (pr : Nonempty (MeasurableMeta (((T).diagonal u).prod
      (RealIsometries.diagonal B (sig.diagonal m))) ≃+ RootDual F))
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H)) :
    let ρ := isometryDiagonal sig (PositiveNorms.model norms hd σ) dim
    Nonempty (Ab (congruence ρ U cp).ker ≃ₜ+ ZMod 2) ∧ Finite (Ab (congruence ρ U cp).ker) := by
  suffices good : PlaneCoordinates.OddGoodGalois r.model Z₁ ((S).actions s) ((S).plane_standard s) from
    odd_central_cuspidal sig dim hd r perf higher higherPlane surface
      (good.cuspidal hd (PositiveNorms.model norms hd σ)) pr U cp
  suffices conductor : LocalGroups.ConductorGalois (alg := r.completion.algebra) (Z₁).points
      (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units r.completion.model from
    conductor.good (alg := r.completion.algebra) (Z₁).points r.completion.model r.completion.norm_eq
  have : ProperSpace (r.v.adicCompletion F) := FiniteIdeles.proper r.v
  have : ProperSpace r.completion.Carrier := FiniteDimensional.proper (r.v.adicCompletion F) _
  exact LocalGroups.ZetaGalois.conductor
    (r := (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units)
    (alg := r.completion.algebra) (Z₁).points r.completion.model r.completion.norm_eq forms

end
end ACSP.Arithmetic
