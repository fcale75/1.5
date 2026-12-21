import ACSP.DimensionConstituents
import ACSP.OddCuspidalACSP

/-! # A numerical local comparison for Theorem B at odd ramification

Instead of a fixed vector it is enough to bound the dimension of
each irreducible local constituent when wild inertia acts by scalars.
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


open FiniteIdeles QuadraticForms

attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
open ClassSet

theorem norm_of_line (V : DivisionModel r) (J : LocalAlgebras B P)
    (u : Aˣ) (one : P.norms.n V.v (V.line J u) = 1) : r.model.normUnits u = 1 := by
  apply Units.ext
  apply (algebraMap K A).injective
  change algebraMap K A (r.model.nrd u.val) = algebraMap K A 1
  rw [r.model.nrd_scalar,map_one]
  apply V.e.injective
  rw [map_mul,V.st,← V.value J,← J.norm,one,Units.val_one,map_one,map_one]

def OddDimension (V : DivisionModel r) (J : LocalAlgebras B P)
    (Q : Y.LocalActions) (std : Q.standard) : Prop :=
  ∃ b : ℕ, ∀ (t : ℕ) [Fact t.Prime], max r.p b < t → 3 < t → SplitAt F t →
    ∀ x : Place B ℚ_[t],
      let s := (V.multiplicative J Q std).splitLine x
      let w := (V.coordinates J Q std).units
      ∀ (U : OpenSubgroup L.H) (cp : IsCompact (U : Set L.H)),
        (∀ g, integralGL (PadicInt.subring t) g → s.split.factor.incl g ∈ U) →
        ∀ (div : DivisionLevel w.factor U.toSubgroup)
          [Fintype (Classes J.points.diagonal.range U.toSubgroup)],
          LocalGroups.DimensionConstituents P.norms (quadraticReciprocity F)
            J.points.diagonal.range s.split.v w cp div

theorem OddDimension.cuspidal [IsUltrametricDist A] [ProperSpace A] [NormedStarGroup A]
    (h : OddDimension V J Q std) : OddCuspidal V J Q std := by
  obtain ⟨b,h⟩ := h
  refine ⟨b,?_⟩
  intro t prime gt large st x s w U cp full div fin
  exact (h t gt large st x U cp full div).projective r.model
    (norm_of_line V J) r.odd r.decay

theorem OddDimension.at_prime (w : RamifiedPrime B)
    (h : OddDimension w.model J Q std) : OddCuspidal w.model J Q std := by
  have : ProperSpace w.completion.Carrier := FiniteDimensional.proper (w.v.adicCompletion F) _
  exact h.cuspidal

end PlaneCoordinates
end
end ACSP.Arithmetic
