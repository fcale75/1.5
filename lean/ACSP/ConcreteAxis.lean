import ACSP.TestingPlaces

/-!
# The restriction to the definite line in the finite adelic plane

All groups, maps, characters and finite projections come from the
quaternion algebra and the given form. The hypothesis on functions
on the definite quotient is separated from these constructions.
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
open AmbientPlane.LocalActions ClassSet
variable {V : OpenSubgroup (groups B d).H}
    {A : AuxiliaryPrimes B 2}
variable {d} (J : LocalAlgebras B P)
    (h : ((factors B d).actions (standard B d)).ComparisonAt V A)
    (cp : IsCompact (V : Set (groups B d).H)) (dense : DenseRange (diagonal B d))

theorem testing_integral (W : Set (M₀).H) (hW : W ∈ 𝓝 1) :
    ∀ᶠ r : testing d A V in cofinite,
      (∀ y ∈ (testBall r J).d.O, (testFactor r).incl ((testBall r J).a (Line.n y)) ∈ W) ∧
      (testFactor r).incl ((testBall r J).a (weyl (testField r))) ∈ W ∧
      (testFactor r).incl (dilateOthers (-1 : (testField r)ˣ)) ∈ W := by
  filter_upwards [(Counting.cofinite_restrict (testing d A V)).eventually
    (second_small d W hW)] with r hr
  let b := splittingAt r
  have ord : (testBall r J).d.O = (r.val.adicCompletionIntegers F).toSubring :=
    second_ring b d J r.property.1
  have eq : (testBall r J).a = secondAxis b d :=
    (local_ball b d J r.property.1).choose_spec.2.2
  rw [ord,eq]
  exact hr b

def definiteTests (A : AuxiliaryPrimes B 2) (V : OpenSubgroup (groups B d).H) : Prop :=
  ∀ i, ∀ r : testing d A V,
    SplitTests J.points.normOne.range (J.firstLine d (A.v i)) (testBall r J).i
      (testBall r J).ψ
      ((WeilInput.canonical A.params A.large).models.weil rfl _ ((A.v i).axis_pair d)).Ω

set_option maxHeartbeats 550000 in
def concreteAxis (tests : definiteTests J A V) :
    AxisSetup (h.setup cp dense) (fun r : testing d A V => testBall r J)
      J.points.normOne.range where
  τ := (J.axis (Q) ((S).plane_standard s)).action
  ct := (J.axis (Q) ((S).plane_standard s)).continuous
  line := by
    rintro _ ⟨u,rfl⟩
    exact ⟨u,J.axis_rational (Q) ((S).plane_standard s) u⟩
  comm := J.axis_commutes (Q) ((S).plane_standard s)
  i l := J.firstLine d (A.v l)
  first l := J.first_axis (Q) ((S).plane_standard s) (A.v l)
  E r := testFactor r
  de l r := ((Q).chart (A.v l)).place.disjoint (secondPlace (splittingAt r) d) (outside r l).symm
  ed l r := (secondPlace (splittingAt r) d).disjoint ((Q).chart (A.v l)).place (outside r l)
  second r := second_ball_axis (splittingAt r) d J r.property.1
  position r := h.position cp dense (secondPlace (splittingAt r) d) r.property.2.2.2.1
  tests := tests
  central r := test_central r cp dense
  centralH r := test_centralH r cp
  integral := testing_integral (A := A) (V := V) J

end FiniteIsometries

end
end ACSP.Arithmetic
