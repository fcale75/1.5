import ACSP.ParityReduction
import ACSP.ReductionSquares
import ACSP.ReductionNear
import ACSP.QuaternionDichotomy

/-! # The embedding of the integral special linear group in the split quaternion algebra -/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel Picard Depth ClassSet
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
open Module SplitUnitary Sp.Line HamiltonSplit
open scoped Quaternion NumberField.AdeleRing
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ}
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {P : LocalGroups.LocalNorms (F := F) L} {J : LocalAlgebras B P}
    {r v : HeightOneSpectrum (𝓞 F)}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Kᵥ" => v.adicCompletion F
local notation "Oᵥ" => v.adicCompletionIntegers F
local notation "Dᵥ" => B.completed v
local notation "Kᵣ" => r.adicCompletion F
local notation "Dᵣ" => B.completed r
namespace FiniteIsometries
open AmbientPlane.LocalActions

open FiniteIdeles

local notation "Oᵣ" => r.adicCompletionIntegers F
local notation "Ωᵣ" => AlgebraicClosure (r.adicCompletion F)


open IsLocalRing
namespace SplitReduction
variable (δ : B.completed r ≃ₐ[r.adicCompletion F] Two (r.adicCompletion F))
    (adj : ∀ x, δ (star x) = adjugate (δ x))
local notation "G" => SpecialLinearGroup (Fin 2) (r.adicCompletionIntegers F)
local notation "π" => residue (r.adicCompletionIntegers F)
local notation "κ" => ResidueField (r.adicCompletionIntegers F)

theorem ct {K : Type} [NontriviallyNormedField K] [CompleteSpace K]
    {a b : K} (d : ℍ[K,a,b] ≃ₐ[K] Two K) : Continuous d ∧ Continuous d.symm :=
  ⟨d.toLinearEquiv.toContinuousLinearEquiv.continuous,
    d.symm.toLinearEquiv.toContinuousLinearEquiv.continuous⟩

def lift : G →* (Dᵣ)ˣ :=
  (Units.map δ.symm.toRingEquiv.toMonoidHom).comp
    (SpecialLinearGroup.toGL.comp (SpecialLinearGroup.map (Oᵣ).subtype))

theorem lift_apply (g : G) :
    δ (lift δ g).val = (Oᵣ).subtype.mapMatrix g.val := δ.apply_symm_apply _

theorem lift_ct : Continuous (lift δ) := by
  have h : Continuous (SpecialLinearGroup.map (n := Fin 2) (Oᵣ).subtype) := by
    apply IsEmbedding.subtypeVal.isInducing.continuous_iff.mpr
    refine continuous_matrix fun i j => ?_
    exact continuous_subtype_val.comp (continuous_subtype_val.matrix_elem i j)
  exact (Units.continuous_map (f := δ.symm.toRingEquiv.toMonoidHom) (ct δ).2).comp
    (SpecialLinearGroup.continuous_toGL.comp h)

include adj in
theorem lift_norm (g : G) : FiniteQuaternions.norm B r (lift δ g) = 1 := by
  apply Units.ext
  have eq := congrArg δ (FiniteQuaternions.scalar B r (lift δ g))
  rw [AlgEquiv.commutes,map_mul,adj,mul_adjugate,lift_apply,← RingHom.map_det,
    g.property,map_one,one_smul] at eq
  exact (algebraMap Kᵣ (Two Kᵣ)).injective (eq.trans (map_one _).symm)

theorem lift_action (b : GL (Fin 2) Oᵣ) (z : (Dᵣ)ˣ) (hb : (Oᵣ).subtype.mapMatrix b.val = δ z.val)
    (g : G) : lift δ (SLReduction.action b g) = z * lift δ g * z⁻¹ := by
  have inv : (Oᵣ).subtype.mapMatrix b.inv = δ z.inv := by
    have h := congrArg (Oᵣ).subtype.mapMatrix b.val_inv
    rw [map_mul,hb,map_one] at h
    exact left_inv_eq_right_inv (show δ z.inv * δ z.val = 1 by rw [← map_mul,z.inv_val,map_one]) h
      |>.symm
  apply Units.ext
  apply δ.injective
  rw [lift_apply,Units.val_mul,Units.val_mul,map_mul,map_mul,lift_apply]
  change (Oᵣ).subtype.mapMatrix (b.val * g.val * b.inv) = _
  rw [map_mul,map_mul,hb,inv]
  rfl

end SplitReduction

end FiniteIsometries
end
end ACSP.Arithmetic

