import ACSP.BinaryStandard
import ACSP.FiniteIsometries
import ACSP.SplitIsometry

/-! # An integral splitting of the Hamilton algebra at every odd prime -/
namespace ACSP.Arithmetic
open Hermitian Hermitian.QuaternionModel Module Topology NumberField IsDedekindDomain Filter
open Matrix SplitUnitary Sp Sp.Parameter
open scoped Quaternion Matrix
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper

namespace BinarySplit
variable {P : Type} [Field P] {a b : P} (u w : P)

theorem adjoint (x : ℍ[P,a,b]) : matrix u w (star x) = adjugate (matrix u w x) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrix,adjugate_fin_two] <;> ring

end BinarySplit

namespace HamiltonSplit
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    (B : QuaternionModel F D) (v : HeightOneSpectrum (𝓞 F))
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Kᵥ" => v.adicCompletion F
local notation "Oᵥ" => v.adicCompletionIntegers F
local notation "Dᵥ" => B.completed v
local notation "σ" => algebraMap F (v.adicCompletion F)

theorem half (odd : (2 : 𝓞 F) ∉ v.asIdeal) : (2 : Kᵥ)⁻¹ ∈ Oᵥ := by
  have h : IsUnit (2 : Oᵥ) := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    have nz := mt (LocalHamilton.reduce_zero v 2).mp odd
    rwa [map_ofNat] at nz
  obtain ⟨x,hx⟩ := h.exists_right_inv
  have e := congrArg (Oᵥ).subtype hx
  rw [map_mul,map_ofNat,map_one] at e
  rw [inv_eq_of_mul_eq_one_right e]
  exact x.property

structure Integral where
  δ : Dᵥ ≃ₐ[Kᵥ] Two Kᵥ
  adj : ∀ x, δ (star x) = adjugate (δ x)
  order : ∀ x, x ∈ IntegralCoefficients.lattice B v ↔ ∀ i j, δ x i j ∈ Oᵥ

theorem exists_integral (ha : B.a = -1) (hb : B.b = -1) (odd : (2 : 𝓞 F) ∉ v.asIdeal) :
    Nonempty (Integral B v) := by
  have units (z : F) (e : z = -1) : σ z ∈ Oᵥ ∧ (σ z)⁻¹ ∈ Oᵥ := by
    rw [e,map_neg,map_one,inv_neg,inv_one]
    exact ⟨neg_mem (one_mem _),neg_mem (one_mem _)⟩
  obtain ⟨a,ia⟩ := units B.a ha
  obtain ⟨b,ib⟩ := units B.b hb
  have na := (map_ne_zero σ).mpr B.first_ne
  have nb := (map_ne_zero σ).mpr B.second_ne
  have it := half v odd
  obtain ⟨u,hu,w,hw,h⟩ := FiniteQuaternions.root_pair v a b ia ib it na nb
  let δ := BinarySplit.equiv u w h na nb
  refine ⟨⟨δ,BinarySplit.adjoint u w,fun x => ?_⟩⟩
  have e := BinarySplit.integral_iff u w (Oᵥ).toSubring h na nb a ia ib it hu hw (δ x)
  change BinarySplit.integral (Oᵥ).toSubring (δ.symm (δ x)) ↔ _ at e
  rwa [AlgEquiv.symm_apply_apply] at e

end HamiltonSplit
end
end ACSP.Arithmetic
