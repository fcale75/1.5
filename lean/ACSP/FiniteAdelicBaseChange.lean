import ACSP.IntegralBasisTopology

/-! # Base change for the finite adeles of any number field -/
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
local notation "e" => Module.Basis.equivFun (Module.Basis.baseChange (S) (integralBasis F))
local notation "D" => Module.Basis.baseChange (S) (integralBasis F)

theorem tensorBasis_expand (z : T) :
    ∑ l, (e z l) ⊗ₜ[ℚ] ((b) l) = z := by
  have h (l : J) : (D).repr z l • (D) l = e z l ⊗ₜ[ℚ] ((b) l) := by
    rw [Basis.baseChange_apply,TensorProduct.smul_tmul',smul_eq_mul,mul_one]
    rfl
  simpa only [h] using (D).sum_repr z

theorem tensorBasis_component (z : T) (l : J) :
    e z l = adelicFunctional ((b).coord l) z := by
  change (D).repr z l = _
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,Finsupp.add_apply,hx,hy,map_add]
  | tmul s x => rw [Basis.baseChange_repr_tmul,adelicFunctional_tmul]; rfl

def tensorBasisHomeo : (T) ≃ₜ (C) where
  toEquiv := (e).toEquiv
  continuous_toFun := by
    change Continuous (e)
    apply continuous_pi
    intro l
    simp only [tensorBasis_component]
    exact (continuous_tensor_iff (K := F) id).mp continuous_id ((b).coord l)
  continuous_invFun := by
    change Continuous (e).symm
    rw [continuous_tensor_iff]
    intro f
    have eq (x : C) : adelicFunctional f ((e).symm x) =
        ∑ l, f ((b) l) • x l := by
      conv_lhs => rw [← tensorBasis_expand ((e).symm x),map_sum]
      simp only [LinearEquiv.apply_symm_apply,adelicFunctional_tmul]
    simp only [eq]
    apply continuous_finsetSum
    intro l _
    simp only [Algebra.smul_def]
    exact continuous_const.mul (continuous_apply l)

def tensorBaseMap : (T) →+* (A) :=
  letI : Algebra ℚ (A) := ((j).comp (algebraMap ℚ F)).toAlgebra
  (Algebra.TensorProduct.lift (φ).toRatAlgHom (j).toRatAlgHom
    (fun _ _ => Commute.all _ _)).toRingHom

theorem tensorBaseMap_tmul (s : S) (x : F) :
    tensorBaseMap (s ⊗ₜ[ℚ] x) = φ s * (j) x := rfl

theorem tensorBaseMap_basis (z : T) : tensorBaseMap z = basisSum F (e z) := by
  conv_lhs => rw [← tensorBasis_expand z,map_sum]
  simp only [tensorBaseMap_tmul]
  rfl

def adelicBaseHomeo : (T) ≃ₜ (A) := tensorBasisHomeo.trans basisSumHomeo

theorem tensorBaseMap_agrees : ⇑(tensorBaseMap (F := F)) = ⇑adelicBaseHomeo :=
  funext tensorBaseMap_basis

def naturalAdelicBase : AdelicBase F where
  equiv := RingEquiv.ofBijective tensorBaseMap (by
    rw [tensorBaseMap_agrees]
    exact adelicBaseHomeo.bijective)
  right x := by
    change tensorBaseMap ((1:S) ⊗ₜ[ℚ] x) = _
    rw [tensorBaseMap_tmul,map_one,one_mul]
  left s v := by
    change tensorBaseMap (s ⊗ₜ[ℚ] (1:F)) v = _
    rw [tensorBaseMap_tmul,map_one,mul_one]
    rfl

theorem naturalAdelicBase_inducing : IsInducing (naturalAdelicBase (F := F)).equiv := by
  change IsInducing (tensorBaseMap (F := F))
  rw [tensorBaseMap_agrees]
  exact adelicBaseHomeo.isInducing

end
end ACSP.Picard.Sim.Away.Quadratic

