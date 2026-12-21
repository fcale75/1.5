import ACSP.DivisionAttachments
import ACSP.ArithmeticAttachments

/-! # One inverse reciprocity map for the ramified prime in the plane argument -/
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
def OddDepth (V : DivisionModel r) (J : LocalAlgebras B P)
    (Q : Y.LocalActions) (std : Q.standard)
    (C : FrobeniusPlaces F) (cft : ClassFieldTheory C) : Prop :=
  ∃ u : WildReciprocity (C.reciprocity cft) V.v, ∃ b : ℕ, ∀ (t : ℕ) [Fact t.Prime], max r.p b < t → 3 < t → SplitAt F t →
    ∀ x : Place B ℚ_[t],
      let s := (V.multiplicative J Q std).splitLine x
      let w := (V.coordinates J Q std).units
      s.split.DivisionDepth (C.reciprocity cft) J.points.diagonal.range w u

theorem OddDepth.attachments [IsUltrametricDist A] {C : FrobeniusPlaces F} {cft : ClassFieldTheory C}
    (h : OddDepth V J Q std C cft) : OddAttachments V J Q std C cft := by
  obtain ⟨u,b,h⟩ := h
  exact ⟨b,fun t _ gt large st x => (h t gt large st x).forms r.prime r.odd V.over r.decay⟩

end PlaneCoordinates
end
end ACSP.Arithmetic
