import ACSP.IntegralBasisBijection

/-! # Continuity in both directions for integral basis coordinates -/
namespace ACSP.Picard.Sim.Away.Quadratic
open NumberField IsDedekindDomain Geometric Local Topology Filter
open scoped NumberField.AdeleRing TensorProduct Classical
noncomputable section
variable {F : Type} [Field F] [NumberField F]
local notation "S" => 𝔸ᶠ[ℚ]
local notation "A" => 𝔸ᶠ[F]
local notation "P" => HeightOneSpectrum (𝓞 ℚ)
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "T" => 𝔸ᶠ[ℚ] ⊗[ℚ] F
attribute [local instance] hausdorff
set_option maxHeartbeats 1100000

open HeightOneSpectrum Arithmetic.Principal FiniteIdeles
attribute [local instance] Hermitian.PrimeTopology.field Hermitian.PrimeTopology.charZero
local notation "O" => 𝓞 F
local notation "ι" => algebraMap (𝓞 F) F
local notation "j" => algebraMap F 𝔸ᶠ[F]
open Module
local notation "B" => integralAdeles F
local notation "J" => Module.Free.ChooseBasisIndex ℤ (𝓞 F)
local notation "R" => RingOfIntegers.basis F
local notation "b" => integralBasis F
local notation "C" => (Module.Free.ChooseBasisIndex ℤ (𝓞 F)) → 𝔸ᶠ[ℚ]
local notation "φ" => adelicScalar F

local notation "box" => Set.univ.pi (fun _ : (J) => (integralAdeles ℚ : Set (S)))

def basisSumEquiv : (C) ≃+ (A) :=
  AddEquiv.ofBijective (basisSum F) ⟨basisSum_injective,basisSum_onto⟩

theorem basisSum_inverse_continuous :
    Continuous (basisSumEquiv (F := F)).symm := by
  let e := basisSumEquiv (F := F)
  have ce : Continuous e := basisSum_continuous
  have cp : IsCompact (box) := isCompact_univ_pi fun _ => FiniteIdeles.compact_integral ℚ
  apply continuous_of_continuousAt_zero
  change Tendsto e.symm (𝓝 0) (𝓝 (e.symm 0))
  rw [map_zero]
  intro s hs
  obtain ⟨u,le,op,mem⟩ := mem_nhds_iff.mp hs
  have cl := ((cp.diff op).image ce).isClosed
  have nz : (0:A) ∉ e '' ((box) \ u) := by
    rintro ⟨x,hx,eq⟩
    exact hx.2 ((show x = 0 from e.injective (eq.trans (map_zero e).symm)).symm ▸ mem)
  have ho : IsOpen (B : Set (A)) := FiniteIdeles.open_integral F
  change e.symm ⁻¹' s ∈ 𝓝 (0:A)
  filter_upwards [ho.mem_nhds (B).zero_mem,cl.isOpen_compl.mem_nhds nz] with y hy hy'
  obtain ⟨x,hx,eq⟩ := basisSum_integral_onto y hy
  change e x = y at eq
  apply le
  rw [← eq,e.symm_apply_apply]
  exact by_contra fun h => hy' ⟨x,⟨hx,h⟩,eq⟩

def basisSumHomeo : (C) ≃ₜ (A) where
  toEquiv := basisSumEquiv.toEquiv
  continuous_toFun := basisSum_continuous
  continuous_invFun := basisSum_inverse_continuous

end
end ACSP.Picard.Sim.Away.Quadratic

