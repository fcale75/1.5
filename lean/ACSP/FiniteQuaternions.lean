import ACSP.UnitStabilizer

/-! # The multiplicative group of the quaternion algebra at the finite places -/
namespace ACSP.Arithmetic
open Hermitian Hermitian.QuaternionModel Module Topology NumberField IsDedekindDomain Filter
open scoped NumberField.AdeleRing Quaternion
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    (B : QuaternionModel F D) (v : HeightOneSpectrum (𝓞 F))
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Kᵥ" => v.adicCompletion F
local notation "Oᵥ" => v.adicCompletionIntegers F
local notation "Dᵥ" => B.completed v
namespace FiniteQuaternions
open IntegralCoefficients
local notation "R" => IntegralCoefficients.lattice B v

theorem disconnected_at : TotallyDisconnectedSpace (Dᵥ)ˣ := by
  have := disconnected B v
  exact ⟨isTotallyDisconnected_of_image Units.continuous_val.continuousOn
    Units.val_injective (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩

theorem countable_at : SigmaCompactSpace (Dᵥ)ˣ := by
  have := countable_compact B v
  have : SigmaCompactSpace (Dᵥ)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isClosedEmbedding.sigmaCompactSpace
  exact Units.isClosedEmbedding_embedProduct.sigmaCompactSpace

def integral : OpenSubgroup (Dᵥ)ˣ :=
  UnitStabilizer.level R (opened B v) (IntegralCoefficients.compact B v)

theorem compact_at : CompactSpace (integral B v) :=
  UnitStabilizer.compact R (LocalAlgebras.integral_one _) (opened B v) (IntegralCoefficients.compact B v)

def groups : LocalGroups Pl where
  G v := (B.completed v)ˣ
  td := disconnected_at B
  sc := countable_at B
  K := integral B
  compact := compact_at B

theorem order :
    ∀ᶠ w : Pl in cofinite, ∀ g : (B.completed w)ˣ, g ∈ integral B w ↔
      integralCoefficients B w g.val ∧ integralCoefficients B w g.inv := by
  filter_upwards [ring_almost_everywhere B] with w m
  exact UnitStabilizer.integral_iff (IntegralCoefficients.lattice B w)
    (LocalAlgebras.integral_one _) m

def reduced : Dᵥ →* Kᵥ where
  toFun x := (x * star x).re
  map_one' := by simp
  map_mul' x y := by
    apply (algebraMap Kᵥ Dᵥ).injective
    rw [map_mul]
    change (↑((x*y*star (x*y)).re) : Dᵥ) = ↑((x*star x).re) * ↑((y*star y).re)
    rw [← QuaternionAlgebra.mul_star_eq_coe,← QuaternionAlgebra.mul_star_eq_coe,
      ← QuaternionAlgebra.mul_star_eq_coe,star_mul,mul_assoc x y,← mul_assoc y]
    have h : Commute (y*star y) (star x) := by
      rw [QuaternionAlgebra.mul_star_eq_coe]
      exact Algebra.commutes (y * star y).re (star x)
    rw [h.eq,← mul_assoc]

theorem reduced_ct : Continuous (reduced B v) :=
  (continuous_apply 0).comp ((homeo B v).continuous.comp (continuous_id.mul continuous_id.star))

def norm : (groups B).G v →* (Kᵥ)ˣ := Units.map (reduced B v)

theorem norm_ct : Continuous (norm B v) := Units.continuous_map (reduced_ct B v)

theorem scalar (g : (Dᵥ)ˣ) : algebraMap Kᵥ Dᵥ (norm B v g).val = g.val * star g.val :=
  (QuaternionAlgebra.mul_star_eq_coe _).symm

end FiniteQuaternions
end
end ACSP.Arithmetic
