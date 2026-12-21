import ACSP.IntegralBasisSum

/-! # Integral coordinates by approximation and compactness -/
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

theorem basisSum_integral_kernel (x : C) (hx : ∀ l, x l ∈ integralAdeles ℚ)
    (hz : basisSum F x = 0) : x = 0 := by
  funext l
  apply recipNat_sep
  intro n
  obtain ⟨z,h,hz'⟩ := basisSum_mod n x hx
  rw [hz,sub_zero] at hz'
  have dv : (n.val : O) ∣ z := by
    rw [divisible_iff]
    intro w
    rw [map_mul]
    exact hz' w
  obtain ⟨u,rfl⟩ := dv
  have he : (((R).repr ((n.val:O)*u) l : ℤ) : S) =
      (n.val:S) * (((R).repr u l : ℤ) : S) := by
    rw [← nsmul_eq_mul,map_nsmul,Finsupp.smul_apply,nsmul_eq_mul,Int.cast_mul,Int.cast_natCast]
  specialize h l
  rw [he,mul_sub,← mul_assoc,recipNat_cancel,one_mul] at h
  have h' := sub_mem (intCast_mem (integralAdeles ℚ) ((R).repr u l)) h
  rwa [sub_sub_cancel] at h'

theorem basisSum_injective : Function.Injective (basisSum F) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨m,hm⟩ := (eventually_all.mpr (fun l => adelic_denominator (x l))).exists
  have h : (fun l => (m.factorial:S) * x l) = (0 : C) := by
    apply basisSum_integral_kernel _ hm
    rw [basisSum_mul,hx,mul_zero]
  funext l
  have e : (m.factorial:S) * x l = 0 := congrFun h l
  let n : ℕ+ := ⟨m.factorial,Nat.factorial_pos m⟩
  have he := congrArg (fun w => recipNat ℚ n * w) e
  change recipNat ℚ n * ((n.val:S) * x l) = recipNat ℚ n * 0 at he
  rw [← mul_assoc,recipNat_cancel,one_mul,mul_zero] at he
  exact he

theorem basisSum_integral_onto (y : A) (hy : y ∈ B) :
    ∃ x : C, x ∈ (box) ∧ basisSum F x = y := by
  let U (n : ℕ+) := {x : C | recipNat F n * (basisSum F x - y) ∈ B}
  have cp : IsCompact (box) := isCompact_univ_pi fun _ => FiniteIdeles.compact_integral ℚ
  have cl (n) : IsClosed (U n) := (FiniteIdeles.compact_integral F).isClosed.preimage
    (continuous_const.mul (basisSum_continuous.sub continuous_const))
  have fin (s : Finset ℕ+) : ((box) ∩ ⋂ n ∈ s, U n).Nonempty := by
    let m : ℕ+ := ∏ n ∈ s, n
    obtain ⟨z,hz⟩ := integral_approx_mod y hy m
    refine ⟨fun l => (((R).repr z l : ℤ) : S),fun l _ => intCast_mem _ _,?_⟩
    apply Set.mem_iInter₂.mpr
    intro n hn
    have dv : n ∣ m := Finset.dvd_prod_of_mem (fun d => d) hn
    obtain ⟨u,hu⟩ := dv
    apply recipNat_dvd (n := m) (show n.val ∣ m.val from ⟨u.val,congrArg PNat.val hu⟩)
    rw [basisSum_integer]
    exact hz
  obtain ⟨x,hx,h⟩ := cp.inter_iInter_nonempty U cl fin
  exact ⟨x,hx,sub_eq_zero.mp (recipNat_sep _ (Set.mem_iInter.mp h))⟩

theorem basisSum_onto : Function.Surjective (basisSum F) := by
  intro y
  obtain ⟨m,hm⟩ := (adelic_denominator y).exists
  obtain ⟨x,_,hx⟩ := basisSum_integral_onto _ hm
  let n : ℕ+ := ⟨m.factorial,Nat.factorial_pos m⟩
  refine ⟨fun l => recipNat ℚ n * x l,?_⟩
  rw [basisSum_mul,adelicScalar_recip,hx,← mul_assoc,
    show recipNat F n * (m.factorial:A) = 1 from recipNat_cancel n,one_mul]

end
end ACSP.Picard.Sim.Away.Quadratic

