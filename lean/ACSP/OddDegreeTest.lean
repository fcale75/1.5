import ACSP.DegreeConstituents
import ACSP.OddDimensionTest

/-! # The formal degree comparison suffices at an odd ramified prime -/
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


open FiniteIdeles QuadraticForms

attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
open ClassSet

def OddDegree (V : DivisionModel r) (J : LocalAlgebras B P)
    (Q : Y.LocalActions) (std : Q.standard) : Prop :=
  ∃ b : ℕ, ∀ (t : ℕ) [Fact t.Prime], max r.p b < t → 3 < t → SplitAt F t →
    ∀ x : Place B ℚ_[t],
      let s := (V.multiplicative J Q std).splitLine x
      let w := (V.coordinates J Q std).units
      ∀ (U : OpenSubgroup L.H) (cp : IsCompact (U : Set L.H)),
        (∀ g, integralGL (PadicInt.subring t) g → s.split.factor.incl g ∈ U) →
        ∀ (div : DivisionLevel w.factor U.toSubgroup)
          [Fintype (Classes J.points.diagonal.range U.toSubgroup)],
          LocalGroups.DegreeConstituents P.norms
            J.points.diagonal.range s.split.v w cp div


theorem OddDegree.dimension (h : OddDegree V J Q std) : OddDimension V J Q std := by
  obtain ⟨b,h⟩ := h
  refine ⟨b,?_⟩
  intro t prime gt large st x s w U cp full div fin
  exact (h t gt large st x U cp full div).dimension r.prime r.odd V.over

theorem OddDegree.at_prime (w : RamifiedPrime B)
    (h : OddDegree w.model J Q std) : OddCuspidal w.model J Q std :=
  OddDimension.at_prime w h.dimension

end PlaneCoordinates
end
end ACSP.Arithmetic
