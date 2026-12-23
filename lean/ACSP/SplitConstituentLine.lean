import ACSP.ConstituentApproximation
import ACSP.SplitTwistFactor
import ACSP.HilbertSplitTransfer

/-! # Strong approximation in any split chart, including nonintegral ones -/
namespace ACSP.LocalGroups
open Topology Filter NumberField IsDedekindDomain Matrix ClassSet FiniteIdeles
open Hermitian Hermitian.QuaternionModel Weil Picard Sp.Line
open Arithmetic Arithmetic.FiniteIsometries Arithmetic.FiniteIsometries.SplitReduction
open scoped NumberField.AdeleRing
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
variable {F : Type} [Field F] [NumberField F]
    {v : HeightOneSpectrum (𝓞 F)} {L : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {A : Type} [DivisionRing A] [StarRing A] [Algebra F A] {B : QuaternionModel F A}
    {Z : LocalNorms (F := F) L} (J : LocalAlgebras B Z)
local notation "K" => v.adicCompletion F
local notation "Spl" => B.completed v ≃ₐ[v.adicCompletion F] Matrix (Fin 2) (Fin 2) (v.adicCompletion F)

def splitChart (δ : Spl) (adj : ∀ x, δ (star x) = adjugate (δ x)) :
    LocalGroups.Split Z.norms (K) where
  v := v
  chart := (chart J δ).symm
  field := RingEquiv.refl _
  det g := by
    let a := (chart J δ).symm g
    have e := congrArg δ (J.norm v a)
    rw [AlgEquiv.commutes,map_mul,adj,mul_adjugate] at e
    have h : (Z.norms.n v a).val = (chart J δ a).val.det := by
      simpa [Algebra.algebraMap_eq_smul_one] using! congrArg (fun m : Matrix (Fin 2) (Fin 2) (K) => m 0 0) e
    unfold a at h
    rw [ContinuousMulEquiv.apply_symm_apply] at h
    exact h

variable {E : Type} [NontriviallyNormedField E] (p : LocalGroups.Split Z.norms E)

def splitAxis : SL E →* Z.norms.ν.ker :=
  Z.norms.single (p.chart.toMonoidHom.comp SpecialLinearGroup.toGL) (by
    intro g
    apply Units.ext
    refine (p.det (SpecialLinearGroup.toGL g)).trans ?_
    change p.field g.val.det = 1
    rw [g.property,map_one])

theorem split_approximation : Approximation Z.norms.ν.ker.subtype (splitAxis p)
    J.points.normOne.range J.points.diagonal.range := by
  apply p.strong_approximation (fun _ => rfl) J.points
  intro g hg one
  refine (J.strong_away p).closure p.toPlace g ?_ one
  intro w
  rw [MonoidHom.mem_ker,← Z.norms.at_place,MonoidHom.mem_ker.mp hg,map_one]

end
end ACSP.LocalGroups
