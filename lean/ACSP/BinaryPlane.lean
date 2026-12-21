import ACSP.BinarySplitComparison

/-! # The parity identity on the definite class sets of a quaternionic plane -/
namespace ACSP.LocalGroups
open NumberField IsDedekindDomain Matrix ClassSet OddDivision FiniteIdeles Hecke
open Hermitian.QuaternionModel
open scoped NumberField.AdeleRing
noncomputable section
variable {F D : Type} [Field F] [NumberField F] [NormedDivisionRing D]
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))} {N : Norms (F := F) L}
    {R : Reciprocity F} {Γ : Subgroup L.H} {U : OpenSubgroup L.H}
    {t : ℕ} [Fact t.Prime] {s : Split N ℚ_[t]} {r : L.Place Dˣ}

open ClassSet.OddShift


open QuadraticForms
def BinaryShifts (N : Norms (F := F) L) (Γ : Subgroup L.H) (r : L.Place Dˣ) : Prop :=
  ∀ (t : ℕ) [Fact t.Prime] (s : Split N ℚ_[t]),
    Nonempty (Standard L s.v (N.n s.v)) → AwayFromTwo s.v → r.v ≠ s.v →
    ∀ (a : ℚ_[t]ˣ) (U : OpenSubgroup L.H), IsCompact (U : Set L.H) →
      (∀ g, integralGL (PadicInt.subring t) g →
        s.factor.incl ((MulAut.conj (SplitCoordinates.dilation a)).symm g) ∈ U) →
      s.BinaryAt (quadraticReciprocity F) Γ r U

end
end ACSP.LocalGroups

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
theorem binary_forms [IsUltrametricDist A]
    (h : LocalGroups.BinaryShifts P.norms J.points.diagonal.range (V.coordinates J Q std).units) :
    ClassicalForms (V := V) (Z := J) (Q := Q) (std := std) ⟨quadraticReciprocity F⟩ := by
  let bad := {v | ¬ Nonempty (LocalGroups.Standard L v (P.n v))}
  have fin : bad.Finite := P.ordinary
  obtain ⟨b,bound⟩ := (fin.image (fun v => Ideal.absNorm v.asIdeal)).bddAbove
  refine ⟨b,?_⟩
  intro t pt gt large st x
  let s := ((V.multiplicative J Q std).splitLine x).split
  have lt : r.p < t := lt_of_le_of_lt (le_max_left _ _) gt
  let _ : Fact r.p.Prime := ⟨r.prime⟩
  have ne : (V.coordinates J Q std).units.v ≠ s.v :=
    (EmbeddingPrime.away x.σ (V.coordinates J Q std).over (ne_of_gt lt)).symm
  have good : Nonempty (LocalGroups.Standard L s.v (P.n s.v)) := by
    by_contra badAt
    have ub : s.v.asIdeal.absNorm ≤ b := bound ⟨s.v,badAt,rfl⟩
    have pos : 0 < s.v.asIdeal.absNorm :=
      Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp s.v.ne_bot)
    have lb : t ≤ s.v.asIdeal.absNorm := Nat.le_of_dvd pos
      ((EmbeddingPrime.nat_mem x.σ _).mp (Ideal.absNorm_mem s.v.asIdeal))
    exact gt.not_ge (lb.trans (ub.trans (le_max_right _ _)))
  constructor
  · intro g hg one
    refine (J.strong_away s).closure s.toPlace g ?_ one
    intro w
    rw [MonoidHom.mem_ker,← P.norms.at_place,MonoidHom.mem_ker.mp hg,map_one]
  intro a U cp full
  exact (h t s good (LocalGroups.odd_embedding x.σ large) ne a U cp full).comparison

end PlaneCoordinates
end
end ACSP.Arithmetic
