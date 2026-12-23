import ACSP.HurwitzScaleExtension
import ACSP.DepthRestrictedAction

/-! # The action of a rational quaternionic similarity on the finite adeles -/
namespace ACSP.Arithmetic.FiniteIsometries
open Hermitian Hermitian.QuaternionModel NumberField IsDedekindDomain Filter
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable {F D I : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] [Fintype I] [DecidableEq I] (B : QuaternionModel F D) (d : I → Fˣ)
    (b : Dˣ) {s : Fˣ} (norm : b.val * star b.val = algebraMap F D s.val)
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "L" => groups B d
variable (v : HeightOneSpectrum (𝓞 F))
local notation "σ" => algebraMap F (v.adicCompletion F)
local notation "β" => Units.map (RingHom.toMonoidHom (B.toLocal (σ))) b
local notation "C" => B.localModel (σ)
local notation "a" => localDiagonal d (σ)

def localScale : (L).G v ≃ₜ* (L).G v :=
  LocalIsometry.scaleChart (C) (a) (β) (B.scalar_norm_local b norm (σ))

theorem almost_scale :
    ∀ᶠ w : Pl in cofinite, ∀ x, localScale B d b norm w x ∈ (L).K w ↔ x ∈ (L).K w := by
  filter_upwards [IntegralCoefficients.ring_almost_everywhere B, integral_rational B b.val,
    integral_rational B b.inv] with w mult hb hi
  intro x
  let f := algebraMap F (w.adicCompletion F)
  exact LocalIsometry.scale_integral (B.localModel f) (localDiagonal d f)
    (Units.map (B.toLocal f).toMonoidHom b) (B.scalar_norm_local b norm f)
    (IntegralCoefficients.lattice B w) mult hb hi x

def adelicScale : (L).H ≃ₜ* (L).H :=
  (L).componentwise (localScale B d b norm) (almost_scale B d b norm)

theorem scale_square (x : (B.hermitian d).group) :
    diagonal B d (B.scalarAction d b norm x) = adelicScale B d b norm (diagonal B d x) := by
  apply RestrictedProduct.ext
  intro w
  exact B.scalar_extension d b norm (algebraMap F (w.adicCompletion F)) x

theorem scale_at (x : (L).G v) :
    adelicScale B d b norm (((L).factor v).incl x) =
      ((L).factor v).incl (localScale B d b norm v x) :=
  (L).component_single (localScale B d b norm) (almost_scale B d b norm) v x

end
end ACSP.Arithmetic.FiniteIsometries
