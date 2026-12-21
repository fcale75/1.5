import ACSP.InvertSubgroup
import ACSP.PlaneSurfaces
import ACSP.TestingPlaces

/-!
# Strong approximation at the second place

At this prime the quaternion algebra is split, but the chosen quadratic
algebra need not split. Both rows of the last basis vector are supported
on the last symplectic pair, so the first two pairs act in its stabilizer.
-/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel Picard Depth
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section

variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D}
    {t m n ℓ : ℕ} [Fact t.Prime] [Fact m.Prime] [Fact n.Prime] [Fact ℓ.Prime]
    {L M : LocalGroups (HeightOneSpectrum (𝓞 F))}

local notation "Pl" => HeightOneSpectrum (𝓞 F)

attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation
open Module SplitUnitary Sp.Line
variable {P : LocalGroups.LocalNorms (F := F) L}


attribute [local instance] FiniteIdeles.proper
open HamiltonSplit
open scoped Quaternion
variable {v : HeightOneSpectrum (𝓞 F)} (c : Integral B v) (d : Fin 3 → Fˣ)
local notation "Kᵥ" => v.adicCompletion F
local notation "Oᵥ" => v.adicCompletionIntegers F
local notation "Dᵥ" => B.completed v
local notation "σ" => algebraMap F (v.adicCompletion F)
local notation "Qᵥ" => B.localModel (algebraMap F (v.adicCompletion F))
local notation "dᵥ" => localDiagonal d (algebraMap F (v.adicCompletion F))

namespace FiniteIsometries
local notation "S" => factors B d
local notation "s" => standard B d
local notation "Q" => IsometryFactors.actions (factors B d) (standard B d)
local notation "M₀" => groups B d

local notation "R" => standardRows (B.localModel σ) (localDiagonal d σ) (Integral.δ c) (Integral.adj c)


theorem second_fixes (g : GroupSp (Fin 2) Kᵥ) :
    ((R).equiv (extendPair 2 Kᵥ g)).val (Pi.basisFun Dᵥ (Fin 3) 2) =
      Pi.basisFun Dᵥ (Fin 3) 2 := by
  let b := Pi.basisFun Dᵥ (Fin 3)
  have firstZero (i : Fin 2) : prefixVec (n := 2) ((R).rows (b 2) i) = 0 := by
    change prefixVec (n := 2) (row c.δ.toRingEquiv b (gramMatrix dᵥ) (b 2) i) = 0
    funext j
    rcases j with j | j <;> fin_cases j <;> simp [b,prefixVec,row_left,row_right,Pi.basisFun_apply]
  apply (R).rows.injective
  funext i
  change (R).rows (((R).action _).val (b 2)) i = _
  rw [RowModel.action_rows,extendPair_act,firstZero,act,mulVec_zero]
  exact (congrArg (fun z => appendPair z (pairAt (Fin.last 2) ((R).rows (b 2) i)))
    (firstZero i).symm).trans (append_prefix _)

theorem second_inside (strong : (Q).SplitStrong) : insideSecond c d := by
  rintro _ ⟨_,⟨g,rfl⟩,rfl⟩
  apply strong.stabilizer.factor v (g := secondChart c d (extendPair 2 Kᵥ g))
  exact second_fixes c d g

theorem second_arithmetic (strong : (Q).SplitStrong)
    (higher : InvertedAt (diagonal B d) v)
    (smaller : InvertedAt ((diagonal B d).comp (B.stabilizer d).subtype) v)
    (U : OpenSubgroup (M₀).H) : secondArithmetic (B := B) d U v := by
  refine ⟨higher.level U,smaller.subgroup ?_ U,fun b => second_inside b d strong⟩
  intro g
  exact strong.stabilizer.factor v ((Q).last_rational v g.property)

end FiniteIsometries
end
end ACSP.Arithmetic
