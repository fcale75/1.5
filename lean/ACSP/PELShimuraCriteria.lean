import ACSP.PELPositiveDimension
import ACSP.PELDualCartan
import ACSP.PELWeightRestriction
import ACSP.PELClassComparison
import ACSP.PELDeligneReal

/-! # Conditions on the Hodge homomorphism for the unitary surface -/
namespace ACSP.Picard.Sim.PEL
open Matrix NegativeLines
open scoped ComplexConjugate Matrix
noncomputable section
local notation "ι" => Complex.I
open NumberField Hermitian.QuaternionModel Inversion.Index Module
open scoped TensorProduct
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    {a : F} [Fact (∀ r : F, r^2 ≠ a + 0*r)]
local notation "E" => QuadraticAlgebra F a 0
local notation "δ" => (QuadraticAlgebra.omega : QuadraticAlgebra F a 0)
local instance : NumberField E := NumberField.of_module_finite F E
local notation "T" => ℝ ⊗[ℚ] (Fin 3 → QuadraticAlgebra F a 0)
local instance : TopologicalSpace (T) := moduleTopology ℝ (T)
local instance : IsModuleTopology ℝ (T) := ⟨rfl⟩
variable (ha : ∀ ν : F →+* ℝ, ν a < 0) (d : Fin 3 → Fˣ)
open Geometric
local notation "B" => LinearMap.BilinForm.baseChange ℝ (pairing δ (diagonalForm a d))

open QuasiSplit
variable (σ : F →+* ℝ) (neg : σ (d 0).val < 0) (pos : ∀ i, i ≠ 0 → 0 < σ (d i).val)
    (other : ∀ ν : F →+* ℝ, ν ≠ σ → ∀ i, 0 < ν (d i).val)
variable (L : RealStructures a d)

open TrivSqZeroExt
local notation "KC" => MonoidHom.ker (pushGroup d (fstHom ℚ ℂ ℂ) a)
local notation "KR" => MonoidHom.ker (pushGroup d (fstHom ℚ ℝ ℝ) a)
local notation "lie" => pelTangent (a := a) d ℝ

structure HodgeConditions : Prop where
  natural : ∀ (S U : Type) [CommRing S] [CommRing U] [Algebra ℝ S] [Algebra ℝ U]
    [Algebra ℚ S] [Algebra ℚ U] [IsScalarTower ℚ ℝ S] [IsScalarTower ℚ ℝ U]
    (f : S →ₐ[ℝ] U) (z : (S ⊗[ℝ] ℂ)ˣ),
    pushGroup d (f.restrictScalars ℚ) a (deligneHom d L S z) = deligneHom d L U (torusUnits f z)
  real : ∀ z : ℂˣ, deligneHom d L ℝ (torusPoint z) = hodgeHom d L z
  rational : ∀ (S : Type) [CommRing S] [Algebra ℝ S] [Algebra ℚ S] [IsScalarTower ℚ ℝ S]
    (u : Sˣ), deligneHom d L S (realSubtorus S u) = rationalWeight S a d u
  central : ∀ (S : Type) [CommRing S] [Algebra ℚ S] (u : Sˣ) (g : groupOver S a d),
    Commute (rationalWeight S a d u) g
  orbit : Set.range (hodgeHom (a := a) d) =
    {h | ∃ g : groupOver ℝ a d, ∀ z, h z = g * hodgeHom d L z * g⁻¹}
  noncentral : ∃ g : groupOver ℝ a d, ¬ Commute (hodgeHom d L imaginaryUnit) g
  adjoint : ∀ k : KC, ∃ p r s : KC, k = p*r*s ∧ TangentWeight d L p (fun _ => 1) ∧
    TangentWeight d L r torusRatio ∧ TangentWeight d L s (fun z => (torusRatio z)⁻¹)
  cartan : ∀ k : KR, pelAd d (differential d k) ≠ 0 →
    0 < -LinearMap.trace ℝ (lie)
      (pelAd d (differential d (tangentConjugate d (hodgeHom d L imaginaryUnit) k)) *
        pelAd d (differential d k))

include ha neg pos other in
theorem hodge_conditions : HodgeConditions d L where
  natural := by intros; apply deligne_natural
  real := deligne_real d L
  rational := by intros; apply deligne_weight
  central := by intros; apply weight_central
  orbit := hodge_orbit ha d σ neg pos other L
  noncentral := hodge_noncentral ha d σ neg pos other L
  adjoint := tangent_weights d L
  cartan := tangent_cartan_positive ha d L σ

end
end ACSP.Picard.Sim.PEL

