import ACSP.CyclicLevels
import ACSP.ClassicalParameters
import ACSP.PrimePowerArtin

/-! # The cuspidal input at odd ramification -/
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
def OddCuspidal (V : DivisionModel r) (J : LocalAlgebras B P)
    (Q : Y.LocalActions) (std : Q.standard) : Prop :=
  ∃ b : ℕ, ∀ (t : ℕ) [Fact t.Prime], max r.p b < t → 3 < t → SplitAt F t →
    ∀ x : Place B ℚ_[t],
      let s := (V.multiplicative J Q std).splitLine x
      let w := (V.coordinates J Q std).units
      s.split.ProjectiveForms (quadraticReciprocity F) J.points.diagonal.range w

def OddMoving (V : DivisionModel r) (J : LocalAlgebras B P)
    (Q : Y.LocalActions) (std : Q.standard) : Prop :=
  ∃ b : ℕ, ∀ (t : ℕ) [Fact t.Prime], max r.p b < t → 3 < t → SplitAt F t →
    ∀ x : Place B ℚ_[t],
      let s := (V.multiplicative J Q std).splitLine x
      let w := (V.coordinates J Q std).units
      s.split.MovingForms (quadraticReciprocity F) J.points.diagonal.range w

theorem OddCuspidal.moving [IsUltrametricDist A] (h : OddCuspidal V J Q std) :
    OddMoving V J Q std := by
  obtain ⟨b,h⟩ := h
  exact ⟨b,fun t _ gt large st x => (h t gt large st x).moving⟩

/-- On the part fixed by principal norm-one units the modified Hecke
operator has eigenvalue two, so the trivial Galois representation suffices. -/
theorem OddMoving.forms [IsUltrametricDist A]
    (h : OddMoving V J Q std) :
    ClassicalForms (V := V) (Z := J) (Q := Q) (std := std) ⟨quadraticReciprocity F⟩ := by
  obtain ⟨b,h⟩ := h
  refine ⟨b,?_⟩
  intro t pt gt large st x
  have lt : r.p < t := lt_of_le_of_lt (le_max_left _ _) gt
  let _ : Fact r.p.Prime := ⟨r.prime⟩
  let s := ((V.multiplicative J Q std).splitLine x).split
  have ne : (V.coordinates J Q std).units.v ≠ s.v :=
    (EmbeddingPrime.away x.σ (V.coordinates J Q std).over (ne_of_gt lt)).symm
  constructor
  · intro g hg one
    refine (J.strong_away s).closure s.toPlace g ?_ one
    intro w
    rw [MonoidHom.mem_ker,← P.norms.at_place,MonoidHom.mem_ker.mp hg,map_one]
  intro a U cp full T grp e i u d χ C atSL trivial sign apart good ram l prime odd over decay
  exact (h t gt large st x).comparison (squareFactors_range B J.points.diagonal)
    ne (SplitCoordinates.dilation a) cp full e i u d χ C atSL trivial sign apart good ram prime odd over decay

/-- No character of the reduced norm needs a Galois representation.
The comparison uses the average over the chosen principal unit. -/
theorem OddCuspidal.forms [IsUltrametricDist A]
    (h : OddCuspidal V J Q std) :
    ClassicalForms (V := V) (Z := J) (Q := Q) (std := std) ⟨quadraticReciprocity F⟩ := by
  exact h.moving.forms

theorem OddCuspidal.parameters [IsUltrametricDist A]
    (h : OddCuspidal V J Q std) (art : PrimePowerArtin F)
    (hd : B.definite) (norm : B.NormTheorem) :
    ClassicalParameters (V := V) (J := J) (Q := Q) (std := std) ⟨quadraticReciprocity F⟩ := by
  obtain ⟨b,h⟩ := h
  refine ⟨⟨art.characters⟩,b,?_⟩
  intro t pt gt large st x
  have lt : r.p < t := lt_of_le_of_lt (le_max_left _ _) gt
  let _ : Fact r.p.Prime := ⟨r.prime⟩
  have ne : (V.coordinates J Q std).units.v ≠ ((V.multiplicative J Q std).splitLine x).split.v :=
    (EmbeddingPrime.away x.σ (V.coordinates J Q std).over (ne_of_gt lt)).symm
  exact LocalGroups.Split.ProjectiveForms.cuspidal J.points (h t gt large st x)
    r.prime r.odd V.over ne
    (LocalGroups.odd_embedding x.σ large) x.field_ct hd norm J.compact_normOne
    P.ordinary (art.characters)

end PlaneCoordinates
end
end ACSP.Arithmetic
