import ACSP.UnitPowerTest
import ACSP.SurfaceComparison
import ACSP.PlaneApproximation
import ACSP.ChangeInvertedLevel
import ACSP.SphericalForms

/-!
# One comparison for the two branches of Theorem B

The surface hypothesis concerns only the places above t. The other
two auxiliary primes, the possible ramified prime and the level of the
original lattice play no role in its statement.
-/
namespace ACSP.Arithmetic
open Auxiliary OddDivision
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Module Sp NumberField IsDedekindDomain
open Detection Kernel Picard Depth
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation

variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ} {t ℓ : ℕ} [Fact t.Prime] [Fact ℓ.Prime]
    {M : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {Y : AmbientPlane B d M}
local notation "Pl" => HeightOneSpectrum (𝓞 F)

namespace AmbientPlane.LocalActions
variable (Q : Y.LocalActions)

def aboveSplit (s : SplitAt F t) (v : (F →ₐ[ℚ] ℚ_[t]) → Place B ℚ_[t])
    (hv : ∀ i, (v i).σ = i.toRingHom) : SplitPlaces v M.H where
  split i := (Q.chart (v i)).place.factor
  disjoint i j ne := (Q.chart (v i)).place.disjoint (Q.chart (v j)).place (by
    change EmbeddingPrime.place (v i).σ ≠ EmbeddingPrime.place (v j).σ
    rw [hv,hv]
    exact fun h => ne (EmbeddingPrime.injective s h))
  cont i := (Q.chart (v i)).place.inc
  part i := (Q.chart (v i)).place.part

def Surfaces : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime], ∃ b : ℕ, ∀ (t : ℕ) [Fact t.Prime], b < t → 3 < t → ℓ ≠ t →
    ∀ (s : SplitAt F t) (v : (F →ₐ[ℚ] ℚ_[t]) → Place B ℚ_[t])
      (hv : ∀ i, (v i).σ = i.toRingHom),
      SurfaceComparison Y.diagonal (Q.aboveSplit s v hv) ℓ

/-- Only the split special linear factors used to compare the surfaces. -/
def FrameApproximation : Prop :=
  ∀ (z : B.PlaneFrame d) {p : ℕ} [Fact p.Prime] (x : Place B ℚ_[p]),
    (x.subgroup z).map (Q.chart x).place.factor.incl ≤ adelic Y.diagonal (specialGroup z)

variable {Q} [IsTotallyReal F]

theorem unitary_of_surfaces (hd : B.definite) (strong : Q.SplitStrong)
    (csp : ∀ v, InvertedAt Y.diagonal v) (surf : Q.Surfaces)
    (U : OpenSubgroup M.H) : Q.UnitaryHypotheses U := by
  refine ⟨⟨0,fun t _ _ _ _ x => ⟨(csp x.prime).level U,strong.coordinate x,
    fun z => strong.special z x⟩⟩,?_⟩
  intro ℓ hl
  obtain ⟨b,h⟩ := surf ℓ
  exact ⟨b,fun A gt => Q.comparison_of_surfaces A hd
    (h A.t gt A.large A.ne A.st A.v A.field)⟩

end AmbientPlane.LocalActions

namespace PlaneCoordinates
variable {K A : Type} [Field K] [NormedDivisionRing A] [StarRing A] [Algebra K A]
    {r : Ramified B K A} {L : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {P : LocalGroups.LocalNorms (F := F) L} {V : DivisionModel r} {Z : LocalAlgebras B P}
    {Q : Y.LocalActions} {std : Q.standard}
    (Δ : (V.coordinates Z Q std).Definite)

def ClassicalForms : Prop :=
  ∃ b : ℕ, ∀ (t : ℕ) [Fact t.Prime], max r.p b < t → 3 < t → SplitAt F t →
    ∀ x : Place B ℚ_[t], ClassicalAt Δ ((V.multiplicative Z Q std).splitLine x)

variable {Δ} [IsTotallyReal F]

set_option maxHeartbeats 800000 in
theorem odd_of_surfaces_at_split (hd : B.definite) (strong : Q.SplitStrong)
    (csp : ∀ v, InvertedAt Y.diagonal v) (surf : Q.Surfaces) (forms : ClassicalForms Δ)
    (U : OpenSubgroup M.H) : Nonempty (Hypotheses Δ U) := by
  obtain ⟨b,h⟩ := forms
  refine ⟨⟨Δ.reciprocity.toFrobeniusPlaces.chevalley,(csp V.v).level U,b,fun t _ gt large st x => ⟨(csp x.prime).level U,
    h t gt large st x,
    strong.coordinate x,fun z => strong.special z x⟩,?_⟩⟩
  intro ℓ hl
  obtain ⟨a,coh⟩ := surf ℓ
  refine ⟨a,?_⟩
  intro t pt gt large ne st _ v hv
  exact comparison_of_surfaces _ ne hd (coh t gt large ne st v hv)

set_option maxHeartbeats 800000 in
theorem odd_of_surfaces (hd : B.definite) (strong : Q.Strong)
    (csp : ∀ v, InvertedAt Y.diagonal v) (surf : Q.Surfaces) (forms : ClassicalForms Δ)
    (U : OpenSubgroup M.H) : Nonempty (Hypotheses Δ U) := by
  exact odd_of_surfaces_at_split hd strong.at_split csp surf forms U

end PlaneCoordinates
end
end ACSP.Arithmetic
