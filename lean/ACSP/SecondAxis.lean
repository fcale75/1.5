import ACSP.SecondSplitting
import ACSP.SecondPlaceCSP
import ACSP.TwoPlaceProjection

/-!
# The stabilizer and the last pair at a second testing place

Fixing the last basis vector fixes its coordinate functional by the
Hermitian pairing. Each row of a split quaternion then gives the
corresponding pair of symplectic coordinates.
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

theorem last_pair (g : GroupSp (Fin 3) Kᵥ)
    (fix : ((R).equiv g).val (Pi.basisFun Dᵥ (Fin 3) 2) = Pi.basisFun Dᵥ (Fin 3) 2) :
    g ∈ (extendPair 2 Kᵥ).range := by
  apply (extendPair_range g).mpr
  intro x
  let a := (R).twice x
  have h := ((R).action g).property a (Pi.basisFun Dᵥ (Fin 3) 2)
  change ((R).action g).val _ = _ at fix
  rw [fix,pair_axis,pair_axis] at h
  have eq : ((R).action g).val a 2 = a 2 :=
    (((dᵥ) 2).isUnit.map (algebraMap Kᵥ Dᵥ)).mul_left_inj.mp h
  have q : pairAt 2 ((R).rows (((R).action g).val a) 0) = pairAt 2 ((R).rows a 0) := by
    rw [pair_row,pair_row,eq]
  rw [RowModel.action_rows,show (R).rows a 0 = x from (R).twice_row x 0] at q
  exact q

theorem rational_second (g : (B.hermitian d).group) (hg : g ∈ B.stabilizer d) :
    (secondPlace c d).factor.proj (diagonal B d g) ∈ (extendPair 2 Kᵥ).range := by
  apply last_pair c d
  let y := (S).loc v g
  have e : (R).equiv ((secondChart c d).symm y) = (S).model v y := by
    exact congrArg ((S).model v) ((secondChart c d).apply_symm_apply y)
  change ((R).equiv ((secondChart c d).symm y)).val _ = _
  rw [e]
  exact (Q).fixes v hg

def insideSecond : Prop :=
  (extendPair 2 Kᵥ).range.map (secondPlace c d).factor.incl ≤
    adelic (diagonal B d) (B.stabilizer d)

def secondFactor (h : insideSecond c d) : SecondPlace (diagonal B d) Kᵥ where
  toFactor := (secondPlace c d).factor
  emb := (secondPlace c d).embedding
  partCt := (secondPlace c d).part
  atRat := rational_second c d
  inside := h

def secondAxis : SL Kᵥ →* GroupSp (Fin 3) Kᵥ :=
  (Qᵥ).splitAxis dᵥ c.δ c.adj 2

theorem second_pair : ActsOnPair 2 (secondAxis c d) :=
  (Qᵥ).splitAxis_pair dᵥ c.δ c.adj 2

variable (J : LocalAlgebras B P)

def secondLine : SL Kᵥ →* P.norms.ν.ker :=
  (J.lineAt v).comp (pairEquiv c.δ.toRingEquiv c.adj ((dᵥ) 2)).symm.toMonoidHom

theorem second_axis (g : SL Kᵥ) :
    (secondPlace c d).factor.incl (secondAxis c d g) =
      (J.axis (Q) ((S).plane_standard s)).action (secondLine c d J g) :=
  J.act_at v (Q) ((S).plane_standard s) _ _ ((Qᵥ).splitAxis_eq dᵥ c.δ c.adj 2 g)

end FiniteIsometries

end
end ACSP.Arithmetic
