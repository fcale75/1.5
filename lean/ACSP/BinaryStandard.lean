import ACSP.FiniteReducedNorm
import ACSP.BinaryIntegral
import ACSP.BinaryUnitNorm

/-! # The standard determinant and level at almost all finite places -/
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
open Matrix
open scoped Matrix
local notation "σ" => algebraMap F (v.adicCompletion F)

theorem integral_both (x : F) :
    ∀ᶠ w : Pl in cofinite,
      algebraMap F (w.adicCompletion F) x ∈ w.adicCompletionIntegers F ∧
      (algebraMap F (w.adicCompletion F) x)⁻¹ ∈ w.adicCompletionIntegers F := by
  filter_upwards [(algebraMap F 𝔸ᶠ[F] x).eventually,(algebraMap F 𝔸ᶠ[F] x⁻¹).eventually]
    with w h k
  rw [← map_inv₀]
  exact ⟨h,k⟩

theorem root_pair {a b : Kᵥ} (ha : a ∈ Oᵥ) (hb : b ∈ Oᵥ)
    (ia : a⁻¹ ∈ Oᵥ) (ib : b⁻¹ ∈ Oᵥ) (it : (2:Kᵥ)⁻¹ ∈ Oᵥ)
    (na : a ≠ 0) (nb : b ≠ 0) :
    ∃ u ∈ Oᵥ, ∃ w ∈ Oᵥ, u^2 - a*w^2 = b := by
  have unit {x : Kᵥ} (h : x ∈ Oᵥ) (i : x⁻¹ ∈ Oᵥ) (n : x ≠ 0) :
      IsUnit (⟨x,h⟩ : Oᵥ) :=
    IsUnit.of_mul_eq_one (⟨x⁻¹,i⟩ : Oᵥ) (Subtype.ext (mul_inv_cancel₀ n))
  have t : IsUnit (2 : Oᵥ) := by
    apply IsUnit.of_mul_eq_one (⟨(2:Kᵥ)⁻¹,it⟩ : Oᵥ)
    apply Subtype.ext
    change (Oᵥ).subtype 2 * (2:Kᵥ)⁻¹ = 1
    rw [map_ofNat,mul_inv_cancel₀ two_ne_zero]
  have := LocalHamilton.henselian v
  have := Finite.of_equiv _ (LocalHamilton.residueEquiv v).toEquiv
  obtain ⟨u,w,h⟩ := binary_unit (unit ha ia na) (unit hb ib nb) t
  refine ⟨u.val,u.property,w.val,w.property,?_⟩
  have e := congrArg (Oᵥ).subtype h
  rw [map_sub,map_pow,map_mul,map_pow] at e
  exact e

set_option maxHeartbeats 600000 in
theorem standard_at (ha : σ B.a ∈ Oᵥ) (hb : σ B.b ∈ Oᵥ)
    (ia : (σ B.a)⁻¹ ∈ Oᵥ) (ib : (σ B.b)⁻¹ ∈ Oᵥ) (it : (2:Kᵥ)⁻¹ ∈ Oᵥ)
    (ord : ∀ g : (Dᵥ)ˣ, g ∈ integral B v ↔
      integralCoefficients B v g.val ∧ integralCoefficients B v g.inv) :
    Nonempty (LocalGroups.Standard (groups B) v (norm B v)) := by
  have na := (map_ne_zero σ).mpr B.first_ne
  have nb := (map_ne_zero σ).mpr B.second_ne
  obtain ⟨u,hu,w,hw,h⟩ := root_pair v ha hb ia ib it na nb
  let s := BinarySplit.equiv u w h na nb
  refine ⟨⟨(BinarySplit.units s).symm,fun g => ?_,fun g => ?_⟩⟩
  · refine (ord ((BinarySplit.units s).symm g)).trans ?_
    have test (m : Matrix (Fin 2) (Fin 2) Kᵥ) : integralCoefficients B v (s.symm m) ↔
        ∀ i j, m i j ∈ Oᵥ :=
      BinarySplit.integral_iff u w (Oᵥ).toSubring h na nb ha ia ib it hu hw m
    exact and_congr (test g.val) (test g.inv)
  · apply Units.ext
    rw [GeneralLinearGroup.val_det_apply]
    change (s.symm g.val * star (s.symm g.val)).re = _
    rw [← BinarySplit.determinant u w h]
    exact congrArg Matrix.det (s.apply_symm_apply g.val)

theorem ordinary : Ordinary B := by
  filter_upwards [integral_both B.a,integral_both B.b,
    integral_both (2:F),order B] with w a b t h
  rw [map_ofNat] at t
  exact standard_at B w a.1 b.1 a.2 b.2 t.2 h

end FiniteQuaternions
end
end ACSP.Arithmetic
