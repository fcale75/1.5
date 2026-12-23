import ACSP.DihedralOrderScalars
import ACSP.DihedralLevelCompact
import ACSP.DihedralAuxiliaryOrder

/-! # Recovering the rational level from the conditions at every finite place -/
namespace ACSP.Hermitian.Orders
open Module Submodule Matrix
open scoped Matrix
noncomputable section
variable {D : Type} [DivisionRing D] [StarRing D] [Algebra ℚ D]
    {p : ℕ} [Fact p.Prime]
open NumberField IsDedekindDomain Topology Arithmetic QuaternionModel
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable (B : QuaternionModel ℚ D) (v : HeightOneSpectrum (𝓞 ℚ))
local notation "Kᵥ" => v.adicCompletion ℚ
local notation "Oᵥ" => v.adicCompletionIntegers ℚ
local notation "Dᵥ" => B.completed v
namespace Coordinates


variable (S : StarSubalgebra ℤ D) (ord : IsOrder S.toSubalgebra)
local notation "Rᵥ" => completedOrder B v S

open MatrixLevel Filter
open scoped NumberField.AdeleRing

include ord in
theorem half_eventual :
    ∀ᶠ w : HeightOneSpectrum (𝓞 ℚ) in cofinite,
      halfScalar B w ∈ completedOrder B w S := by
  filter_upwards [(algebraMap ℚ 𝔸ᶠ[ℚ] (2:ℚ)⁻¹).eventually] with w hw
  exact scalar_mem B w S ord _ hw

variable {I : Type} [Fintype I] [DecidableEq I] (M : Matrix I I D)
local notation "h" => algebraMap ℚ D (2:ℚ)⁻¹

omit [StarRing D] in
theorem twice : h + h = 1 := by
  rw [← map_add,show (2:ℚ)⁻¹ + 2⁻¹ = 1 by norm_num,map_one]

theorem rational_level :
    (∃ Y : Matrix I I S, M = 1 + (inclusion S).inc.mapMatrix Y +
      (inclusion S).inc.mapMatrix Y) ↔ ∀ i j, h * (M - 1) i j ∈ S := by
  constructor
  · rintro ⟨Y,rfl⟩ i j
    let Z := (inclusion S).inc.mapMatrix Y
    rw [show 1 + Z + Z - 1 = Z + Z by abel,Matrix.add_apply,mul_add,← add_mul,twice,one_mul]
    exact (Y i j).property
  · intro f
    refine ⟨Matrix.of fun i j => ⟨_,f i j⟩,?_⟩
    ext i j
    change M i j = (1 : Matrix I I D) i j + h * (M - 1) i j + h * (M - 1) i j
    rw [add_assoc,← add_mul,twice,one_mul,Matrix.sub_apply,add_sub_cancel]

include ord in
theorem local_test :
    (∃ Y : Matrix I I S, M = 1 + (inclusion S).inc.mapMatrix Y +
      (inclusion S).inc.mapMatrix Y) ↔
    ∀ w : HeightOneSpectrum (𝓞 ℚ), congruent (completedOrder B w S)
      (halfScalar B w) ((localMap B w).mapMatrix M) := by
  rw [rational_level]
  have eq (w : HeightOneSpectrum (𝓞 ℚ)) (i j : I) :
      localMap B w (h * (M - 1) i j) =
        halfScalar B w * ((localMap B w).mapMatrix M - 1) i j := by
    rw [map_mul,← map_one (localMap B w).mapMatrix,← map_sub]
    rfl
  constructor
  · intro f w i j
    rw [← eq]
    exact local_mem B w S (f i j)
  · intro f i j
    apply (order_local_global B S ord _).mpr
    intro w
    rw [eq]
    exact f w i j
end Coordinates
end
end ACSP.Hermitian.Orders
