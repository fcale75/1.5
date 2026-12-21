import ACSP.FiniteQuaternions
import ACSP.PositiveApproximation

/-!
# Local surjectivity of the reduced norm from the global norm theorem

Choose a totally positive rational element in the desired local square
class. Its rational quaternion preimage only needs a scalar correction.
-/
namespace ACSP.Arithmetic
open Hermitian Hermitian.QuaternionModel Module Topology NumberField IsDedekindDomain Filter
open scoped NumberField.AdeleRing Quaternion
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    (B : QuaternionModel F D) (v : HeightOneSpectrum (𝓞 F))
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Kᵥ" => v.adicCompletion F
local notation "Oᵥ" => v.adicCompletionIntegers F
local notation "Dᵥ" => B.completed v
namespace FiniteQuaternions
open IntegralCoefficients
local notation "R" => IntegralCoefficients.lattice B v
local notation "σ" => algebraMap F (v.adicCompletion F)

theorem rational (y : Dˣ) :
    (norm B v (Units.map (B.toLocal σ).toMonoidHom y)).val = σ (B.nrd y.val) := by
  apply (algebraMap Kᵥ Dᵥ).injective
  rw [scalar,← B.local_scalar,B.nrd_scalar,map_mul,B.local_star]
  rfl

theorem central_norm (u : (Kᵥ)ˣ) :
    (norm B v (Units.map (algebraMap Kᵥ Dᵥ).toMonoidHom u)).val = u.val^2 := by
  apply (algebraMap Kᵥ Dᵥ).injective
  rw [scalar,sq,map_mul]
  change algebraMap Kᵥ Dᵥ u.val * star (algebraMap Kᵥ Dᵥ u.val) = _
  rw [(B.localModel σ).star_scalar]

theorem onto (normThm : B.NormTheorem) : Function.Surjective (norm B v) := by
  intro x
  obtain ⟨a,na,pos,u,eq⟩ := positive_in_class v x
  obtain ⟨z,hz⟩ := normThm a na pos
  have nz : z ≠ 0 := by
    rintro rfl
    exact na (by rw [← hz]; simp [nrd])
  let y : Dˣ := Units.mk0 z nz
  let g : (groups B).G v := Units.map (B.toLocal σ).toMonoidHom y
  let h : (groups B).G v := Units.map (algebraMap Kᵥ Dᵥ).toMonoidHom u
  have e : norm B v g = x * norm B v h := by
    apply Units.ext
    rw [Units.val_mul,show (norm B v g).val = _ from rational B v y,
      show (norm B v h).val = _ from central_norm B v u]
    exact (congrArg σ hz).trans eq
  exact ⟨g*h⁻¹,by rw [map_mul,map_inv,e,mul_inv_cancel_right]⟩

def Ordinary : Prop :=
  ∀ᶠ w : Pl in cofinite, Nonempty (LocalGroups.Standard (groups B) w (norm B w))

def localNorms (normThm : B.NormTheorem) (std : Ordinary B) :
    LocalGroups.LocalNorms (F := F) (groups B) where
  n := norm B
  ct := norm_ct B
  surj w := onto B w normThm
  ordinary := std

def algebras (normThm : B.NormTheorem) (std : Ordinary B) :
    LocalAlgebras B (localNorms B normThm std) where
  model w := ContinuousMulEquiv.refl (B.completed w)ˣ
  norm w := scalar B w
  order := order B

end FiniteQuaternions
end
end ACSP.Arithmetic
