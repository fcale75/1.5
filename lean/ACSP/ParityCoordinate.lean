import ACSP.ParityCentralReps

/-! # Local matrix coordinates and the valuation of the norm -/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel Picard Depth ClassSet
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
open Module SplitUnitary Sp.Line HamiltonSplit
open scoped Quaternion NumberField.AdeleRing
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ}
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {P : LocalGroups.LocalNorms (F := F) L} {J : LocalAlgebras B P}
    {r v : HeightOneSpectrum (𝓞 F)}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Kᵥ" => v.adicCompletion F
local notation "Oᵥ" => v.adicCompletionIntegers F
local notation "Dᵥ" => B.completed v
local notation "Kᵣ" => r.adicCompletion F
local notation "Dᵣ" => B.completed r
namespace FiniteIsometries
open AmbientPlane.LocalActions

open TwoLines FiniteIdeles

namespace AtOdd
variable (J : LocalAlgebras B P) (d : Fin 3 → Fˣ)
    (S : Set (HeightOneSpectrum (𝓞 F))) (good : ∀ q : S, regularAt B q.val)
    (C : FiniteIdeles.Reciprocity F) {R : ReductionAtTwo B r}
    (M : (Galois F →* GL (Fin 2) (Coeff 2)) → Prop)

variable (U : AtReduction J R) {W Z : Submodule (Coeff 2) (P.norms.ν.ker → Coeff 2)}
    {A E G : Set (HeightOneSpectrum (𝓞 F))} {ε : TwoLines.Quadratic (Galois F)}

variable (Y : L.Box)

variable (hr : r ∈ E) (un : regularOff J d Y E)


variable (c : Integral B v) (X : Balls.Local (Coeff 2) P.norms.ν.ker (v.adicCompletion F))
    (ei : X.i = secondLine c d J) (eO : X.d.O = (v.adicCompletionIntegers F).toSubring)

def coordinate (ei : X.i = secondLine c d J) (eO : X.d.O = (v.adicCompletionIntegers F).toSubring) :
    Balls.SplitCoordinate (P := Kᵥ) P.norms.ν.ker.subtype X.i X.d.O where
  B := (secondGL c d J).factor.proj
  coord g := by
    rw [ei,Subgroup.subtype_apply,← second_SL,(secondGL c d J).factor.left]
    rfl
  v x := WithZero.log (Valued.v x)
  mul a b ha hb := by
    rw [map_mul,WithZero.log_mul (Valued.v.ne_zero_iff.mpr ha) (Valued.v.ne_zero_iff.mpr hb)]
  unit := by
    rw [eO]
    intro a ha
    rw [HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.mp ha,WithZero.log_one]

theorem coordinate_ord (g : L.H) :
    (coordinate J d c X ei eO).ord g = (FiniteIdeles.val v (P.norms.ν g)).toAdd := by
  have e : (component v (P.norms.ν g)).val = ((secondGL c d J).factor.proj g).val.det :=
    (secondGL c d J).determinant.det g
  change WithZero.log (Valued.v ((secondGL c d J).factor.proj g).val.det) = _
  rw [← e,component_val,← coe_val]
  rfl


theorem approximation : ClassSet.Approximation P.norms.ν.ker.subtype
    (secondLine c d J) J.points.normOne.range J.points.diagonal.range := by
  let p := secondGL c d J
  have strong : p.strong J.points := by
    intro g hg one
    refine (J.strong_away p).closure p.toPlace g ?_ one
    intro w
    rw [MonoidHom.mem_ker,← P.norms.at_place,MonoidHom.mem_ker.mp hg,map_one]
  exact p.strong_approximation (second_SL c d J) J.points strong

theorem continuous_line :
    Continuous (fun x : Kᵥ => P.norms.ν.ker.subtype (secondLine c d J (n x))) := by
  have cn : Continuous (n : Kᵥ → SL Kᵥ) := by
    apply IsEmbedding.subtypeVal.isInducing.continuous_iff.mpr
    refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j <;> first | exact continuous_const | exact continuous_id
  exact continuous_subtype_val.comp ((continuous_second c d J).comp cn)

end AtOdd

end FiniteIsometries
end
end ACSP.Arithmetic

