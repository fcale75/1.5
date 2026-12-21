import ACSP.ParityNorm

/-! # Conjugation by a rational quaternion on the norm-one adeles -/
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

variable (J : LocalAlgebras B P)

def twistBy (β : Dˣ) : P.norms.ν.ker ≃* P.norms.ν.ker :=
  MulAut.conjNormal (J.points.diagonal β)

theorem twistBy_continuous (β : Dˣ) : Continuous (twistBy J β) :=
  (continuous_const.mul continuous_subtype_val |>.mul continuous_const).subtype_mk _

theorem twistBy_rational (v : Pl) (β : Dˣ) :
    ∀ δ ∈ J.points.normOne.range, twistBy J β δ ∈ J.points.normOne.range := by
  rintro _ ⟨u,rfl⟩
  let y := β * Unitary.toUnits u * β⁻¹
  have hy : J.points.diagonal y = (twistBy J β (J.points.normOne u)).val := by
    unfold y
    rw [map_mul,map_mul,map_inv]
    rfl
  obtain ⟨w,hw⟩ := J.points.of_norm_one v (hy.symm ▸ (twistBy J β (J.points.normOne u)).property)
  refine ⟨w,Subtype.ext ?_⟩
  change J.points.diagonal (Unitary.toUnits w) = _
  rw [hw,hy]

section
variable {K : Type} [Field K]

def conjugateSL (b : GL (Fin 2) K) (g : SL K) : SL K :=
  ⟨(b * SpecialLinearGroup.toGL g * b⁻¹).val,by
    change (GeneralLinearGroup.det (b * SpecialLinearGroup.toGL g * b⁻¹)).val = 1
    rw [map_mul,map_mul,map_inv,show GeneralLinearGroup.det (SpecialLinearGroup.toGL g) = 1 from
      Units.ext g.property,mul_one,mul_inv_cancel,Units.val_one]⟩

theorem conjugateSL_matrix (b : GL (Fin 2) K) (g : SL K) :
    (conjugateSL b g).val * b.val = b.val * g.val := by
  change (b * SpecialLinearGroup.toGL g * b⁻¹ * b).val = _
  rw [inv_mul_cancel_right]
  rfl

end

variable (c : Integral B v) (d : Fin 3 → Fˣ)

def twistMatrix (β : Dˣ) : GL (Fin 2) Kᵥ :=
  (secondGL c d J).factor.proj (J.points.diagonal β)

theorem twistMatrix_det (β : Dˣ) :
    (twistMatrix J c d β).val.det = algebraMap F Kᵥ (B.nrd β.val) := by
  change (turned c d (J.model v (J.rational v β))).val.det = _
  rw [← det_turned,J.norm_rational]
  rfl

theorem twistBy_second (β : Dˣ) (g : SL Kᵥ) :
    twistBy J β (secondLine c d J g) = secondLine c d J (conjugateSL (twistMatrix J c d β) g) := by
  apply Subtype.ext
  change J.points.diagonal β * (secondLine c d J g).val * (J.points.diagonal β)⁻¹ = _
  rw [← second_SL,← second_SL,Factor.conjugate_incl]
  exact congrArg (secondGL c d J).factor.incl (Units.ext rfl)

end FiniteIsometries
end
end ACSP.Arithmetic

