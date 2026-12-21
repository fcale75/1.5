import ACSP.AdelicAxis
import ACSP.EmbeddingPrime
import ACSP.CoordinateCompletion
import ACSP.StandardPlace

/-! # The diagonal map and the split factors of the ambient group -/
namespace ACSP.LocalGroups.Place
open Topology
variable {ι P : Type} [Group P] [TopologicalSpace P] {M : LocalGroups ι} (v : M.Place P)

theorem embedding : IsEmbedding v.factor.incl :=
  Function.LeftInverse.isEmbedding v.factor.left v.pr v.inc

theorem part : Continuous v.factor.part := v.inc.comp v.pr

theorem range : v.factor.incl.range = (M.factor v.v).incl.range := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨v.chart y,rfl⟩
  rintro ⟨y,rfl⟩
  obtain ⟨z,rfl⟩ := v.chart.surjective y
  exact ⟨z,rfl⟩

end ACSP.LocalGroups.Place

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

structure AmbientPlane (B : QuaternionModel F D) (d : Fin 3 → Fˣ)
    (M : LocalGroups (HeightOneSpectrum (𝓞 F))) where
  loc : ∀ v, (B.hermitian d).group →* M.G v
  integral : ∀ g, ∀ᶠ v in cofinite, loc v g ∈ M.K v

namespace AmbientPlane
variable (Y : AmbientPlane B d M)

def diagonal : (B.hermitian d).group →* M.H where
  toFun g := RestrictedProduct.mk (fun v => Y.loc v g) (Y.integral g)
  map_one' := by
    apply RestrictedProduct.ext
    exact fun v => map_one (Y.loc v)
  map_mul' g h := by
    apply RestrictedProduct.ext
    exact fun v => map_mul (Y.loc v) g h

structure Chart (Y : AmbientPlane B d M) (w : Place B ℚ_[t]) where
  e : GroupSp (Fin 3) ℚ_[t] ≃ₜ* M.G (EmbeddingPrime.place w.σ)
  scalar : ∀ g, e (w.rational d g) = Y.loc (EmbeddingPrime.place w.σ) g

variable {Y} {w : Place B ℚ_[t]} (c : Y.Chart w)

def Chart.place : M.Place (GroupSp (Fin 3) ℚ_[t]) := ⟨EmbeddingPrime.place w.σ,c.e⟩

theorem Chart.rational (g : (B.hermitian d).group) :
    c.place.factor.proj (Y.diagonal g) = w.rational d g := by
  change c.e.symm (Y.loc _ g) = _
  rw [← c.scalar,ContinuousMulEquiv.symm_apply_apply]

def CentralAt (Y : AmbientPlane B d M) (U : OpenSubgroup M.H) (v : Pl) :=
  Centrality (p Y.diagonal U).ker (p Y.diagonal U) (M.factor v).incl.range

def Chart.auxiliary {U : OpenSubgroup M.H} (h : Y.CentralAt U (EmbeddingPrime.place w.σ)) :
    AuxiliaryFactor (p Y.diagonal U) (j Y.diagonal U) w where
  toFactor := c.place.factor
  atRational := c.rational
  central := by rw [c.place.range]; exact h
  emb := c.place.embedding
  cont := c.place.part

end AmbientPlane
end
end ACSP.Arithmetic
