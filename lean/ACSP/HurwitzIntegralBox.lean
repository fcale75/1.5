import ACSP.HurwitzOrderIntersection
import ACSP.HurwitzPlaneImage
import ACSP.HamiltonBox

/-! # The compact open subgroup preserving the Hurwitz order at every finite place -/
namespace ACSP.Hurwitz.Arithmetic.LocalOrder
open Hermitian Hermitian.QuaternionModel NumberField IsDedekindDomain HeightOneSpectrum
open ACSP.Arithmetic Topology Filter
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable (v : HeightOneSpectrum (𝓞 ℚ))
local notation "Kᵥ" => v.adicCompletion ℚ
local notation "Oᵥ" => v.adicCompletionIntegers ℚ
local notation "Dᵥ" => hamilton.completed v
local notation "ι" => scalarMap v
open FiniteIsometries
local notation "F₀" => factors hamilton signature
local notation "L₀" => groups hamilton signature
local notation "δ₀" => diagonal hamilton signature
local notation "G₀" => Form.group (hamilton.hermitian signature)

theorem compact_lattice {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] (B : QuaternionModel F D) (d : Fin 3 → Fˣ) (w : HeightOneSpectrum (𝓞 F))
    (U : Set (B.completed w)) (zero : 0 ∈ U) (one : 1 ∈ U) (op : IsOpen U) (cp : IsCompact U) :
    IsCompact (LocalIsometry.level (B.localModel (algebraMap F (w.adicCompletion F)))
      (localDiagonal d (algebraMap F (w.adicCompletion F))) U op cp : Set (points B d w)) :=
  isCompact_iff_compactSpace.mpr (LocalIsometry.level_compact _ _ U zero one op cp)

def atPlace : OpenSubgroup (points hamilton signature v) :=
  LocalIsometry.level (hamilton.localModel (ι)) (localDiagonal signature (ι))
    (completedOrder v : Set Dᵥ) (opened v) (compact v)

theorem compact_atPlace :
    IsCompact (atPlace v : Set (points hamilton signature v)) :=
  compact_lattice hamilton signature v (completedOrder v : Set Dᵥ)
    (completedOrder v).zero_mem (completedOrder v).one_mem (opened v) (compact v)

theorem standard_odd (odd : (2 : 𝓞 ℚ) ∉ v.asIdeal) : atPlace v = (L₀).K v := by
  apply OpenSubgroup.ext
  intro x
  change x ∈ LocalIsometry.stabilizer (hamilton.localModel (ι)) (localDiagonal signature (ι))
    (completedOrder v : Set Dᵥ) ↔ _
  rw [odd_lattice v odd]
  rfl

def box : LocalGroups.Box (L₀) where
  U := atPlace
  compact := compact_atPlace
  equal := HamiltonSplit.almost_odd.mono fun w hw => standard_odd w hw

theorem mem_atPlace (g : points hamilton signature v) :
    g ∈ atPlace v ↔ (∀ m n, LocalIsometry.rows g m n ∈ completedOrder v) ∧
      (∀ m n, LocalIsometry.rows g⁻¹ m n ∈ completedOrder v) :=
  LocalIsometry.integral_iff (hamilton.localModel (ι)) (localDiagonal signature (ι))
    (completedOrder v : Set Dᵥ) (completedOrder v).zero_mem (completedOrder v).one_mem
    (fun _ x _ y => (completedOrder v).add_mem x y)
    (fun _ x _ y => (completedOrder v).mul_mem x y) g

end
end ACSP.Hurwitz.Arithmetic.LocalOrder
