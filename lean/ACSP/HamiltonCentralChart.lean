import ACSP.HamiltonChart
import ACSP.InitialTheta

/-! # The central inversion in split coordinates at every odd place -/
namespace ACSP.Arithmetic
open Hermitian Hermitian.QuaternionModel Module Topology NumberField IsDedekindDomain Filter
open Matrix SplitUnitary Sp Sp.Parameter
open scoped Quaternion Matrix
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper

namespace HamiltonSplit

variable {P I : Type} [Field P] [Fintype I] [DecidableEq I]

variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} {v : HeightOneSpectrum (𝓞 F)}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Kᵥ" => v.adicCompletion F
local notation "Oᵥ" => v.adicCompletionIntegers F
local notation "Dᵥ" => B.completed v
local notation "σ" => algebraMap F (v.adicCompletion F)

variable (S : Integral B v) (d : I → Fˣ)
local notation "a" => localDiagonal d σ
local notation "C" => B.localModel σ

theorem Integral.central_chart (c : (Kᵥ)ˣ) :
    S.chart d c (levi (gramMatrix (fun _ : I => (-1 : (Kᵥ)ˣ)))) =
      (FiniteIsometries.factors B d).loc v (inversion B d) := by
  apply ((FiniteIsometries.factors B d).model v).injective
  rw [IsometryFactors.loc_apply]
  change ((C).standardRows (a) S.δ S.adj).equiv (change c (levi _)) = _
  rw [change_torus]
  symm
  apply Subtype.ext
  apply LinearEquiv.toLinearMap_injective
  apply (Pi.basisFun (B.Local σ) I).ext
  intro j
  let b := Pi.basisFun (B.Local σ) I
  change (B.localGroup d σ (inversion B d)).val (b j) = _
  rw [show b j = _ from (basis_map (B.toLocal σ) j).symm,localGroup,extendGroup_point]
  change B.toLocal σ ∘ (-Pi.basisFun D I j) = _
  have neg : B.toLocal σ ∘ (-Pi.basisFun D I j) = -b j := by
    rw [show b j = _ from (basis_map (B.toLocal σ) j).symm]
    funext k
    simp
  rw [neg,basis_map]
  exact ((B.localModel σ).torus_negates (localDiagonal d σ) S.δ S.adj
    (fun _ : I => (-1 : (Kᵥ)ˣ)) (i := j) rfl).symm

end HamiltonSplit
end
end ACSP.Arithmetic

