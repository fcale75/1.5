import ACSP.ProjectiveForms
import ACSP.OddDepth

/-! # Projective compatibility for the plane at an odd ramified prime -/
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


open FiniteIdeles
def OddProjective (V : DivisionModel r) (J : LocalAlgebras B P)
    (Q : Y.LocalActions) (std : Q.standard)
    (C : FrobeniusPlaces F) (cft : ClassFieldTheory C) : Prop :=
  ∃ b : ℕ, ∀ (t : ℕ) [Fact t.Prime], max r.p b < t → 3 < t → SplitAt F t →
    ∀ x : Place B ℚ_[t],
      let s := (V.multiplicative J Q std).splitLine x
      let w := (V.coordinates J Q std).units
      s.split.ProjectiveForms (C.reciprocity cft) J.points.diagonal.range w

theorem OddDepth.projective [IsUltrametricDist A] {C : FrobeniusPlaces F} {cft : ClassFieldTheory C}
    (h : OddDepth V J Q std C cft) : OddProjective V J Q std C cft := by
  obtain ⟨u,b,h⟩ := h
  refine ⟨b,?_⟩
  intro t pt gt large st x
  dsimp only
  intro U cv full div _
  exact (h t gt large st x U cv full div).projective

theorem OddProjective.parameters [IsUltrametricDist A] {C : FrobeniusPlaces F} {cft : ClassFieldTheory C}
    (h : OddProjective V J Q std C cft) (ar : C.arithmetic)
    (hd : B.definite) (norm : B.NormTheorem) :
    ClassicalParameters (V := V) (J := J) (Q := Q) (std := std) ⟨C.reciprocity cft⟩ := by
  obtain ⟨b,h⟩ := h
  refine ⟨⟨C.characters ar cft⟩,b,?_⟩
  intro t pt gt large st x
  have lt : r.p < t := lt_of_le_of_lt (le_max_left _ _) gt
  let _ : Fact r.p.Prime := ⟨r.prime⟩
  have ne : (V.coordinates J Q std).units.v ≠ ((V.multiplicative J Q std).splitLine x).split.v :=
    (EmbeddingPrime.away x.σ (V.coordinates J Q std).over (ne_of_gt lt)).symm
  exact LocalGroups.Split.ProjectiveForms.cuspidal J.points (h t gt large st x)
    r.prime r.odd V.over ne
    (LocalGroups.odd_embedding x.σ large) x.field_ct hd norm J.compact_normOne
    P.ordinary (C.characters ar cft)

end PlaneCoordinates
end
end ACSP.Arithmetic

