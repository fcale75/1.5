import ACSP.OrdinaryCuspidal
import ACSP.FixedSurfaceACSP

/-! # Theorem B at an odd division place using ordinary tame comparison -/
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
def OddOrdinary (V : DivisionModel r) (J : LocalAlgebras B P)
    (Q : Y.LocalActions) (std : Q.standard) : Prop :=
  ∃ b : ℕ, ∀ (t : ℕ) [Fact t.Prime], max r.p b < t → 3 < t → SplitAt F t →
    ∀ x : Place B ℚ_[t],
      let s := (V.multiplicative J Q std).splitLine x
      let w := (V.coordinates J Q std).units
      s.split.OrdinaryForms J.points w

def OddTame (V : DivisionModel r) (J : LocalAlgebras B P)
    (Q : Y.LocalActions) (std : Q.standard) : Prop :=
  LocalGroups.TameClassTest P.norms J.points.diagonal.range (V.coordinates J Q std).units

theorem OddOrdinary.cuspidal (forms : OddOrdinary V J Q std) (tame : OddTame V J Q std) :
    OddCuspidal V J Q std := by
  obtain ⟨b,h⟩ := forms
  refine ⟨b,?_⟩
  intro t pt gt large st x
  exact LocalGroups.Split.OrdinaryForms.projective J.points P.ordinary
    r.prime r.odd V.over tame (h t gt large st x)

end PlaneCoordinates
end
end ACSP.Arithmetic

namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel
attribute [local instance] Regular.normed Regular.algebra Regular.complete Regular.conjugation
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
noncomputable section

variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D]
    {B : QuaternionModel F D} [IsTotallyReal F]

open Module

variable {W : Type} [AddCommGroup W] [Module D W] [FiniteDimensional D W]
    {H : Form D W} {σ : F →+* ℝ} {e : W} {a : F} {m : ℕ}
    [CharZero D]
    (sig : Signature H σ e a) (dim : 3 + m = finrank D W)

local notation "N" => FiniteIsometries.groups B (sig.diagonal m)
local notation "T" => FiniteIsometries.factors B (sig.diagonal m)
local notation "S" => FiniteIsometries.factors B (sig.diagonal m ∘ Sum.inl)
local notation "u" => FiniteIsometries.standard B (sig.diagonal m)
local notation "s" => FiniteIsometries.standard B (sig.diagonal m ∘ Sum.inl)


local instance : Fact (∀ r : F, r ^ 2 ≠ B.a + 0*r) := B.field_condition

variable (hd : B.definite)
local notation "norms" => QuadraticForms.reduced_norm F
local notation "Z₁" => FiniteQuaternions.algebras B (PositiveNorms.model norms hd σ)
  (FiniteQuaternions.ordinary B)

set_option maxHeartbeats 3600000 in
theorem odd_tame_surface
    (r : RamifiedPrime B)
    (higher : ∀ v, InvertedAt ((T).diagonal u) v)
    (higherPlane : ∀ v, InvertedAt ((S).diagonal s) v)
    (surface : Picard.FixedLocalization B.a σ (Units.mk0 a sig.nonzero))
    (forms : PlaneCoordinates.OddOrdinary r.model Z₁ ((S).actions s) ((S).plane_standard s))
    (tame : PlaneCoordinates.OddTame r.model Z₁ ((S).actions s) ((S).plane_standard s))
    (pr : Nonempty (MeasurableMeta (((T).diagonal u).prod
      (RealIsometries.diagonal B (sig.diagonal m))) ≃+ RootDual F))
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H)) :
    let ρ := isometryDiagonal sig (PositiveNorms.model norms hd σ) dim
    Nonempty (Ab (congruence ρ U cp).ker ≃ₜ+ ZMod 2) ∧ Finite (Ab (congruence ρ U cp).ker) := by
  exact odd_fixed_surface sig dim hd r higher higherPlane surface
    (forms.cuspidal tame) pr U cp

end
end ACSP.Arithmetic
