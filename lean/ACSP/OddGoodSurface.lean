import ACSP.GoodPrimeGalois
import ACSP.OddTameSurface

/-! # Theorem B with a single cuspidal Galois hypothesis at the odd place -/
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
def OddGoodGalois (V : DivisionModel r) (J : LocalAlgebras B P)
    (Q : Y.LocalActions) (std : Q.standard) : Prop :=
  LocalGroups.GoodPrimeGalois J.points (V.coordinates J Q std).units

theorem OddGoodGalois.cuspidal [IsUltrametricDist A] (hd : B.definite) (norm : B.NormTheorem)
    (forms : OddGoodGalois V J Q std) : OddCuspidal V J Q std := by
  have h : LocalGroups.GoodPrimeGalois J.points (V.coordinates J Q std).units := forms
  have ordinary : OddOrdinary V J Q std := by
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
    exact h.ordinary J.points hd norm J.compact_normOne s good.some
      (LocalGroups.odd_embedding x.σ large) ne
  have tame : OddTame V J Q std :=
    h.tame.all J.points P.ordinary r.prime r.odd V.over hd norm J.compact_normOne
  exact ordinary.cuspidal tame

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
theorem odd_good_surface
    (r : RamifiedPrime B)
    (higher : ∀ v, InvertedAt ((T).diagonal u) v)
    (higherPlane : ∀ v, InvertedAt ((S).diagonal s) v)
    (surface : Picard.FixedLocalization B.a σ (Units.mk0 a sig.nonzero))
    (forms : PlaneCoordinates.OddGoodGalois r.model Z₁ ((S).actions s) ((S).plane_standard s))
    (pr : Nonempty (MeasurableMeta (((T).diagonal u).prod
      (RealIsometries.diagonal B (sig.diagonal m))) ≃+ RootDual F))
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H)) :
    let ρ := isometryDiagonal sig (PositiveNorms.model norms hd σ) dim
    Nonempty (Ab (congruence ρ U cp).ker ≃ₜ+ ZMod 2) ∧ Finite (Ab (congruence ρ U cp).ker) := by
  exact odd_fixed_surface sig dim hd r higher higherPlane surface
    (forms.cuspidal hd (PositiveNorms.model norms hd σ)) pr U cp

end
end ACSP.Arithmetic
