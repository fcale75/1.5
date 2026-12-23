import ACSP.DihedralCompletedChart
import ACSP.DenseIsometry

/-! # Integral coordinates in an arbitrary rational quaternion basis -/
namespace ACSP.Hermitian.Orders
open Module Submodule Matrix
open scoped Matrix
noncomputable section
variable {F : Type} [Field F] [NumberField F] {D : Type} [DivisionRing D] [StarRing D] [Algebra F D]
    {p : ℕ} [Fact p.Prime]
open NumberField IsDedekindDomain Topology Arithmetic QuaternionModel
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable (B : QuaternionModel F D) (v : HeightOneSpectrum (𝓞 F))
local notation "Kᵥ" => v.adicCompletion F
local notation "ι" => algebraMap F (v.adicCompletion F)

local notation "e" => Pi.basisFun F (Fin 4)
local notation "Oᵥ" => v.adicCompletionIntegers F

namespace Coordinates
variable (z : (Fin 4 → F) ≃ₗ[F] (Fin 4 → F))

def lift (x : Fin 4 → Kᵥ) (i : Fin 4) : Kᵥ :=
  ∑ j, x j * (ι) (z (e j) i)

theorem lift_rational (x : Fin 4 → F) :
    lift v z ((ι) ∘ x) = (ι) ∘ z x := by
  funext i
  have eq : ∑ j, x j • z (e j) = z x := by
    simpa only [map_sum,map_smul,Pi.basisFun_repr] using congrArg z ((e).sum_repr x)
  unfold lift
  simp only [Function.comp_apply,← map_mul,← map_sum]
  apply congrArg (ι)
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using congrFun eq i

theorem lift_continuous : Continuous (lift v z) :=
  continuous_pi fun _ => continuous_finsetSum _ fun j _ =>
    (continuous_apply j).mul continuous_const

theorem lift_left : Function.LeftInverse (lift v z.symm) (lift v z) := by
  let f : Fin 4 → F → Kᵥ := fun _ => ι
  have h : DenseRange (Pi.map f) := DenseRange.piMap (f := f) (fun _ => v.denseRange_algebraMap F)
  have eq : lift v z.symm ∘ lift v z = id := by
    apply h.equalizer ((lift_continuous v z.symm).comp (lift_continuous v z)) continuous_id
    funext x
    change lift v z.symm (lift v z ((ι) ∘ x)) = (ι) ∘ x
    rw [lift_rational,lift_rational,LinearEquiv.symm_apply_apply]
  exact fun x => congrFun eq x

def homeo : (Fin 4 → Kᵥ) ≃ₜ (Fin 4 → Kᵥ) where
  toFun := lift v z
  invFun := lift v z.symm
  left_inv := lift_left v z
  right_inv := lift_left v z.symm
  continuous_toFun := lift_continuous v z
  continuous_invFun := lift_continuous v z.symm

def coordinates (b : D ≃ₗ[F] (Fin 4 → F)) : B.completed v ≃ₜ (Fin 4 → Kᵥ) :=
  (IntegralCoefficients.homeo B v).trans (homeo v (B.vector.trans b))

def localMap : D →+* B.completed v := B.toLocal (ι)

theorem rational (b : D ≃ₗ[F] (Fin 4 → F)) (x : D) :
    coordinates B v b (localMap B v x) = (ι) ∘ b x := by
  obtain ⟨y,rfl⟩ := B.vector.surjective x
  change lift v (B.vector.trans b) ((B.localModel (ι)).vector.symm (B.toLocal (ι) (B.vector y))) = _
  rw [B.local_vector,LinearEquiv.symm_apply_apply]
  exact lift_rational v (B.vector.trans b) y

end Coordinates
end
end ACSP.Hermitian.Orders
