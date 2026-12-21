import ACSP.SplitCuspidalTests
import ACSP.PlaneSurfaces
import ACSP.SplitDefinite
import ACSP.WeakDiagonal

/-!
# Applying the individual eigenform theorem in both branches of B

The finite class set and the simultaneous decomposition are obtained
before using any Galois representations. The split case uses left differences to
remove all functions of the norm before comparing traces.
-/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel Picard Depth ClassSet
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section

variable {F D K A : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] [Field K] [NormedDivisionRing A] [StarRing A] [Algebra K A]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ} {r : Ramified B K A}
    {L M : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {P : LocalGroups.LocalNorms (F := F) L}
    {J : LocalAlgebras B P}

namespace PlaneCoordinates
variable {Y : AmbientPlane B d M} {V : DivisionModel r} {Q : Y.LocalActions} {std : Q.standard}
    (Δ : (V.coordinates J Q std).Definite)

def ClassicalParameters : Prop :=
  Nonempty (FiniteIdeles.AbelianInput Δ.reciprocity) ∧
  ∃ b : ℕ, ∀ (t : ℕ) [Fact t.Prime], max r.p b < t → 3 < t → SplitAt F t →
    ∀ x : Place B ℚ_[t],
      let s := (V.multiplicative J Q std).splitLine x
      let w := (V.coordinates J Q std).units
      s.split.CuspidalAt Δ.reciprocity J.points.diagonal.range w
        (w.localNorm P.norms) (principalUnits A)

theorem ClassicalParameters.forms {Δ : (V.coordinates J Q std).Definite}
    (h : ClassicalParameters Δ) (hd : B.definite) (norm : B.NormTheorem) :
    ClassicalForms Δ := by
  obtain ⟨⟨abelian⟩,b,h⟩ := h
  refine ⟨b,?_⟩
  intro t pt gt large st x
  refine SphericalAt.classical ?_ (lt_of_le_of_lt (le_max_left _ _) gt)
  exact ⟨J.strong_away ((V.multiplicative J Q std).splitLine x).split,
    LocalGroups.Split.standard_of_cuspidal J.points (h t gt large st x) abelian
      (LocalGroups.odd_embedding x.σ large) x.field_ct
      (LocalGroups.LocalNormMap.division _) hd norm J.compact_normOne⟩

end PlaneCoordinates

namespace FiniteIsometries
open Module SplitUnitary Sp.Line AmbientPlane.LocalActions
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper

def SplitParameters (d : Fin 3 → Fˣ) (J : LocalAlgebras B P) : Prop :=
  ∃ C : FiniteIdeles.Reciprocity F,
  ∃ b : ℕ, ∀ A : AuxiliaryPrimes B 2, b < A.t →
    (∀ l, ∀ r : eligible d A,
      let q := secondBall r.property.2.1.some d J r.property.1
      (firstGL d J (A.v l)).CuspidalAt C J.points.diagonal.range
        (secondGL r.property.2.1.some d J).toPlace GeneralLinearGroup.det (principalGL q.d.O q.m)) ∧
    parityAtTwo d J (eligible d A) (fun r => ⟨r.property.1,r.property.2.1⟩)

theorem SplitParameters.forms [IsTotallyReal F] (h : SplitParameters d J) (hd : B.definite) (norm : B.NormTheorem) :
    SplitDefinite d J := by
  obtain ⟨C,b,h⟩ := h
  refine ⟨C.toFrobeniusPlaces.chevalley,C.toFrobeniusPlaces.tests,b,?_⟩
  intro A gt
  obtain ⟨attach,two⟩ := h A gt
  refine ⟨fun l => J.strong_away (firstGL d J (A.v l)),fun l r => ?_,two⟩
  let v : HamiltonSplit.OddPlace F := ⟨r.val,r.property.1⟩
  apply LocalGroups.Split.classical_of_cuspidal J.points (first_SL d J (A.v l))
    J.compact_normOne hd _ norm P.ordinary _ _ v.prime v.odd v.over (attach l r)
  · exact fun e => r.property.2.2.2.2.2 ⟨l,e.symm⟩
  intro g
  have eq := (local_ball r.property.2.1.some d J r.property.1).choose_spec.2.1
  unfold secondBall
  rw [eq,second_SL]

end FiniteIsometries
end
end ACSP.Arithmetic
