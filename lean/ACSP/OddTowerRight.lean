import ACSP.HurwitzScaleSplit
import ACSP.HurwitzScaleAdeles
import ACSP.OddTowerAdelicBlock

/-! # The local symplectic similitude attached to right multiplication -/
namespace ACSP.Arithmetic.FiniteIsometries
open Hermitian Hermitian.QuaternionModel NumberField IsDedekindDomain Filter
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable {I : Type} [Fintype I] [DecidableEq I] {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] (B : QuaternionModel F D) (d : I → Fˣ)
    (b : Dˣ) {s : Fˣ} (norm : b.val * star b.val = algebraMap F D s.val)
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "L" => groups B d
variable (v : HeightOneSpectrum (𝓞 F))
local notation "σ" => algebraMap F (v.adicCompletion F)
local notation "β" => Units.map (RingHom.toMonoidHom (B.toLocal (σ))) b
local notation "C" => B.localModel (σ)
local notation "a" => localDiagonal d (σ)
open Sp
variable (c : HamiltonSplit.Integral B v)
local notation "K₀" => v.adicCompletion F
local notation "q₀" => splitFactor c d

def rightMatrix : Vec I (K₀) ≃ₗ[K₀] Vec I (K₀) :=
  LocalIsometry.symplecticScale (C) (a) (β) c.δ c.adj

include norm in
theorem right_matrix_mult (x y : Vec I (K₀)) :
    form (rightMatrix B d b v c x) (rightMatrix B d b v c y) =
      (σ) s.val * form x y :=
  LocalIsometry.symplectic_multiplier (C) (a) (β)
    (B.scalar_norm_local b norm (σ)) c.δ c.adj x y

theorem right_matrix_act (g : (L).H) (x : Vec I (K₀)) :
    rightMatrix B d b v c (act ((q₀).factor.proj g) x) =
      act ((q₀).factor.proj (adelicScale B d b norm g)) (rightMatrix B d b v c x) :=
  LocalIsometry.scale_intertwines (C) (a) (β)
    (B.scalar_norm_local b norm (σ)) c.δ c.adj (g v) x

end
end ACSP.Arithmetic.FiniteIsometries

