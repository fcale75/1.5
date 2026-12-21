import ACSP.PlaneClassical
import ACSP.StrongAway
import ACSP.SphericalLevel
import ACSP.AutomorphicForms

/-!
# Classical input at one standard split level

For the definite quaternion algebra, use ordinary strong approximation
for norm one away from the split place. Only ask for eigenforms at
levels containing the standard maximal compact at that place.
-/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section

variable {F D K A : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] [Field K] [NormedDivisionRing A] [StarRing A] [Algebra K A]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ} {r : Ramified B K A}
    {t m n ℓ : ℕ} [Fact t.Prime] [Fact m.Prime] [Fact n.Prime] [Fact ℓ.Prime]
    {L M : LocalGroups (HeightOneSpectrum (𝓞 F))}
local notation "Pl" => HeightOneSpectrum (𝓞 F)

namespace PlaneCoordinates
variable {Y : AmbientPlane B d M} {P : LocalGroups.LocalNorms (F := F) L}
    {C : PlaneCoordinates r Y P}

open ClassSet


structure SphericalAt (Δ : C.Definite) {x : Place B ℚ_[t]} (s : C.SplitLine x) : Prop where
  strong : StrongAway (C.points.diagonal.comp Unitary.toUnits)
    (fun v => (P.norms.n v).ker) (EmbeddingPrime.place x.σ)
  forms : s.split.StandardForms Δ.reciprocity C.points.diagonal.range C.units
    (C.units.localNorm P.norms) (principalUnits A)

theorem SphericalAt.classical {Δ : C.Definite} {x : Place B ℚ_[t]} {s : C.SplitLine x}
    (h : SphericalAt Δ s) (gt : r.p < t) : ClassicalAt Δ s := by
  constructor
  · intro g hg one
    refine h.strong.closure s.split.toPlace g ?_ one
    intro v
    rw [MonoidHom.mem_ker,← P.norms.at_place,MonoidHom.mem_ker.mp hg,map_one]
  intro a U cp full
  let _ : Fact r.p.Prime := ⟨r.prime⟩
  have ne : C.units.v ≠ s.split.v := (EmbeddingPrime.away x.σ C.over (ne_of_gt gt)).symm
  have hs : s.split.Spherical (Coeff 2) Δ.reciprocity C.points.diagonal.range C.units := by
    intro V cv hv
    obtain ⟨E⟩ := h.forms V cv hv
    exact E.division
  obtain ⟨E⟩ := s.split.adjust_forms hs ne (SplitCoordinates.dilation a) U cp full
  intro T grp e i u d χ C atSL triv sign apart good ram l prime odd over decay
  exact E.comparison (s := s.split) e i u d χ C atSL triv sign apart good ram prime odd over decay

end PlaneCoordinates
end
end ACSP.Arithmetic
