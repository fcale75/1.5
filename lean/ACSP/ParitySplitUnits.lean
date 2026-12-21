import ACSP.ParityUnits
import ACSP.ReductionSplit

/-! # The preimage of GL₂ of the integer ring at the split place above two -/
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


namespace SplitReduction
variable (J : LocalAlgebras B P)
    (δ : B.completed r ≃ₐ[r.adicCompletion F] Two (r.adicCompletion F))
    (adj : ∀ x, δ (star x) = adjugate (δ x))
    (two : (2 : 𝓞 F) ∈ r.asIdeal)


def chart : L.G r ≃ₜ* GL (Fin 2) Kᵣ where
  toMulEquiv := (J.model r).toMulEquiv.trans (Units.mapEquiv δ.toRingEquiv.toMulEquiv)
  continuous_toFun := (Units.continuous_map (f := δ.toRingEquiv.toMonoidHom) (ct δ).1).comp
    (J.model r).continuous
  continuous_invFun := (J.model r).symm.continuous.comp
    (Units.continuous_map (f := δ.symm.toRingEquiv.toMonoidHom) (ct δ).2)

theorem scalar_integral (b : Kᵣˣ) (hb : b ∈ localUnits r) :
    integralGL (Oᵣ).toSubring (chart J δ (J.scalar r b)) := by
  have sc (a : Kᵣˣ) (ha : a.val ∈ Oᵣ) :
      ∀ i j, (chart J δ (J.scalar r a)).val i j ∈ Oᵣ := by
    intro i j
    change δ (J.model r (J.scalar r a)).val i j ∈ Oᵣ
    rw [J.scalar_apply]
    change δ (algebraMap Kᵣ Dᵣ a.val) i j ∈ Oᵣ
    rw [AlgEquiv.commutes,Algebra.algebraMap_eq_smul_one,Matrix.smul_apply,smul_eq_mul,one_apply]
    split <;> simp [ha]
  refine ⟨sc b hb.1,?_⟩
  have hi := sc b⁻¹ hb.2
  rw [map_inv,map_inv] at hi
  exact hi

include adj in
theorem norm_det (g : (P.norms.n r).ker) : (chart J δ g.val).val.det = 1 := by
  have eq := congrArg δ (J.norm r g.val)
  rw [MonoidHom.mem_ker.mp g.property,Units.val_one,map_one,map_one,map_mul,adj,mul_adjugate] at eq
  change (δ (J.model r g.val).val).det = 1
  simpa using congrArg (fun m : Two Kᵣ => m 0 0) eq.symm

theorem image (g : (P.norms.n r).ker) (h : integralGL (Oᵣ).toSubring (chart J δ g.val)) :
    g.val ∈ ((reduction δ adj two).localInclusion J).range := by
  let X : Matrix (Fin 2) (Fin 2) Oᵣ := of fun i j => ⟨_,h.1 i j⟩
  have det : X.det = 1 := by
    apply (show Function.Injective (Oᵣ).subtype from Subtype.val_injective)
    rw [RingHom.map_det,map_one]
    exact norm_det J δ adj g
  refine ⟨⟨X,det⟩,?_⟩
  apply (J.model r).injective
  change J.model r ((J.model r).symm (lift δ ⟨X,det⟩)) = _
  rw [ContinuousMulEquiv.apply_symm_apply]
  apply Units.ext
  apply δ.injective
  exact lift_apply δ ⟨X,det⟩

def atReduction : AtOdd.AtReduction J (reduction δ adj two) where
  U := (fullGL (O := (Oᵣ).toSubring) (Valued.isOpen_integer _)).comap
    (chart J δ).toMonoidHom (chart J δ).continuous
  cp := by
    have : CompactSpace (Oᵣ).toSubring := local_compact r
    exact (chart J δ).toHomeomorph.isCompact_preimage.mpr
      (fullGL.compact (O := (Oᵣ).toSubring) (Valued.isOpen_integer _))
  scalars _ h := integralGL.iff_units.mp (scalar_integral J δ _ h)
  full g h := image J δ adj two g (integralGL.iff_units.mpr h)

end SplitReduction

end FiniteIsometries
end
end ACSP.Arithmetic

