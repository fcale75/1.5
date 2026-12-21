import ACSP.TestingPlaces
import Mathlib.Topology.Algebra.Group.Matrix

/-!
# The multiplicative group on the first and second lines

Extend both maps from the determinant-one group to the full matrix
group. The second splitting can be any splitting of the local order.
-/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel Picard Depth
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section

variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D}
    {t m n ℓ : ℕ} [Fact t.Prime] [Fact m.Prime] [Fact n.Prime] [Fact ℓ.Prime]
    {L M : LocalGroups (HeightOneSpectrum (𝓞 F))}

local notation "Pl" => HeightOneSpectrum (𝓞 F)

attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation
open Module SplitUnitary Sp.Line
variable {P : LocalGroups.LocalNorms (F := F) L}


attribute [local instance] FiniteIdeles.proper
open HamiltonSplit
open scoped Quaternion
variable {v : HeightOneSpectrum (𝓞 F)} (c : Integral B v) (d : Fin 3 → Fˣ)
local notation "Kᵥ" => v.adicCompletion F
local notation "Oᵥ" => v.adicCompletionIntegers F
local notation "Dᵥ" => B.completed v
local notation "σ" => algebraMap F (v.adicCompletion F)
local notation "Qᵥ" => B.localModel (algebraMap F (v.adicCompletion F))
local notation "dᵥ" => localDiagonal d (algebraMap F (v.adicCompletion F))

namespace FiniteIsometries
local notation "S" => factors B d
local notation "s" => standard B d
local notation "Q" => IsometryFactors.actions (factors B d) (standard B d)
local notation "M₀" => groups B d
open AmbientPlane.LocalActions ClassSet LocalGroups
variable (J : LocalAlgebras B P) (x : Place B ℚ_[t])

def firstGL : LocalGroups.Split P.norms ℚ_[t] where
  v := x.prime
  chart := (x.completedUnits d).symm.trans (J.model x.prime).symm
  field := x.field.symm
  det g := by
    have h := x.det_of_norm d _ _ (J.norm x.prime ((J.model x.prime).symm
      ((x.completedUnits d).symm g)))
    rw [ContinuousMulEquiv.apply_symm_apply,ContinuousMulEquiv.apply_symm_apply] at h
    exact h

theorem first_SL (g : SL ℚ_[t]) :
    (firstGL d J x).factor.incl (SpecialLinearGroup.toGL g) = (J.firstLine d x g).val := by
  obtain ⟨u,rfl⟩ := (x.completedLine d).surjective g
  unfold LocalAlgebras.firstLine
  rw [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,MulEquiv.symm_apply_apply,
    ← x.completedUnits_unitary]
  change (L.factor x.prime).incl ((J.model x.prime).symm
    ((x.completedUnits d).symm (x.completedUnits d (Unitary.toUnits u)))) = _
  rw [ContinuousMulEquiv.symm_apply_apply]
  rfl

private theorem cont {K : Type} [NontriviallyNormedField K] [CompleteSpace K] {a b : K}
    (δ : ℍ[K,a,b] ≃ₐ[K] Two K) : Continuous δ ∧ Continuous δ.symm :=
  ⟨δ.toLinearEquiv.toContinuousLinearEquiv.continuous,
    δ.symm.toLinearEquiv.toContinuousLinearEquiv.continuous⟩

def turned : (Dᵥ)ˣ ≃ₜ* GL (Fin 2) Kᵥ :=
  continuousPairUnits c.δ.toRingEquiv ((dᵥ) 2) (cont c.δ).1 (cont c.δ).2

theorem det_turned (g : L.G v) : (P.norms.n v g).val = (turned c d (J.model v g)).val.det := by
  have eq := congrArg c.δ (J.norm v g)
  rw [AlgEquiv.commutes,map_mul,c.adj,mul_adjugate,Algebra.algebraMap_eq_smul_one] at eq
  refine Eq.trans ?_ (pairUnits_det c.δ.toRingEquiv ((dᵥ) 2) (J.model v g)).symm
  simpa using congrArg (fun m : Two Kᵥ => m 0 0) eq

def secondGL : LocalGroups.Split P.norms Kᵥ where
  v := v
  chart := (turned c d).symm.trans (J.model v).symm
  field := RingEquiv.refl _
  det g := by
    change (P.norms.n v ((J.model v).symm ((turned c d).symm g))).val = g.val.det
    rw [det_turned c d J,ContinuousMulEquiv.apply_symm_apply,ContinuousMulEquiv.apply_symm_apply]

theorem second_SL (g : SL Kᵥ) :
    (secondGL c d J).factor.incl (SpecialLinearGroup.toGL g) = (secondLine c d J g).val := by
  let f := pairEquiv c.δ.toRingEquiv c.adj ((dᵥ) 2)
  obtain ⟨u,rfl⟩ := f.surjective g
  have eq : SpecialLinearGroup.toGL (f u) = turned c d (Unitary.toUnits u) :=
    (pairUnits_unitary c.δ.toRingEquiv c.adj _ _).symm
  change (L.factor v).incl ((J.model v).symm ((turned c d).symm (SpecialLinearGroup.toGL (f u)))) =
    (J.lineAt v (f.symm (f u))).val
  rw [eq,ContinuousMulEquiv.symm_apply_apply,MulEquiv.symm_apply_apply]
  rfl

theorem continuous_second : Continuous (secondLine c d J) := by
  apply IsEmbedding.subtypeVal.isInducing.continuous_iff.mpr
  have eq : Subtype.val ∘ secondLine c d J =
      (secondGL c d J).factor.incl ∘ SpecialLinearGroup.toGL := (funext (second_SL c d J)).symm
  rw [eq]
  exact (secondGL c d J).inc.comp SpecialLinearGroup.continuous_toGL

end FiniteIsometries

end
end ACSP.Arithmetic
