import ACSP.TwistAverageGalois
import ACSP.OddGoodSurface

/-! # Moving the auxiliary prime while retaining the norm-one test -/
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
theorem trace_cuspidal [IsUltrametricDist A] (hd : B.definite) (norm : B.NormTheorem)
    (forms : LocalGroups.TraceProjectiveGalois J.points (V.coordinates J Q std).units) :
    OddMoving V J Q std := by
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
  exact forms.projective J.points hd norm J.compact_normOne s good.some
    (LocalGroups.odd_embedding x.σ large) ne

end PlaneCoordinates
end
end ACSP.Arithmetic
