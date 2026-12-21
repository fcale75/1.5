import ACSP.CurveFamilyPower
import ACSP.CurveLineDual

/-! # An integral basis permits separation of the odd summands -/
namespace ACSP.Arithmetic.HamiltonSplit
open Hermitian Hermitian.QuaternionModel Module Topology NumberField IsDedekindDomain Filter Inversion Sp
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
variable {F I J : Type} [Field F] [NumberField F] [Fintype I] [Fintype J]
open HamiltonCurve
open scoped Classical
variable {k : Type} [Field k] [CharP k 2]

variable [DecidableEq J] (b : Basis J ℚ F)
    (e : ∀ v : OddPlace F, (Fin 2 → FieldAt v) →+ Points k)
    (v : OddPlace F)
local notation "Kᵥ" => FieldAt v
local notation "σᵥ" => algebraMap F (FieldAt v)
namespace CurvePlane


def StableBasis : Prop := ∀ a : 𝓞 F, ∃ z : J → J → ℤ,
  ∀ i j, (z i j : ℚ) = b.coord i (b j * algebraMap (𝓞 F) F a)

theorem stable_integral (F : Type) [Field F] [NumberField F] :
    StableBasis (NumberField.integralBasis F) := by
  intro a
  refine ⟨fun i j => (RingOfIntegers.basis F).repr (RingOfIntegers.basis F j * a) i,?_⟩
  intro i j
  rw [Basis.coord_apply,integralBasis_apply,← map_mul,integralBasis_repr_apply]
  simp

def values : (Fin 2 → Kᵥ) →+ (J → Points k) where
  toFun y j := e v (σᵥ (b.traceDual j) • y)
  map_zero' := by funext; simp
  map_add' := by intros; funext; simp [smul_add]

omit [CharP k 2] in
theorem values_scalar (a : 𝓞 F) (i : J) (z : J → ℤ)
    (h : ∀ j, (z j : ℚ) = b.coord i (b j * algebraMap (𝓞 F) F a)) (y : Fin 2 → Kᵥ) :
    ∑ j, z j • values b e v y j = values b e v (Residues.embed v a • y) i := by
  have ex : ∑ j, z j • b.traceDual j = algebraMap (𝓞 F) F a * b.traceDual i := by
    simpa only [one_smul] using LineTate.dual_expansion b (algebraMap (𝓞 F) F a)
      i 1 z (by simpa only [one_smul] using h)
  let ψ : F →+ Points k := (e v).comp
    ((smulAddHom Kᵥ (Fin 2 → Kᵥ)).flip y |>.comp (σᵥ).toAddMonoidHom)
  have eq := congrArg ψ ex
  rw [map_sum] at eq
  simp only [map_zsmul] at eq
  change ∑ j, z j • ψ (b.traceDual j) = e v (σᵥ (b.traceDual i) • (Residues.embed v a • y))
  rw [eq,smul_smul,mul_comm (σᵥ (b.traceDual i))]
  change e v (σᵥ (algebraMap (𝓞 F) F a * b.traceDual i) • y) = _
  rw [map_mul]
  rfl

end CurvePlane

end
end ACSP.Arithmetic.HamiltonSplit

