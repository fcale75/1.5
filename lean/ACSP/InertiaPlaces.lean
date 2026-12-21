import ACSP.InertiaWildPower
import ACSP.InertiaCyclotomicValue

/-! # The local subgroups of the global Galois group -/
namespace ACSP.FiniteIdeles
open NumberField IsDedekindDomain HeightOneSpectrum IsUltrametricDist
noncomputable section
variable {F : Type} [Field F] [NumberField F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "K₂" => PadicAlgCl 2
open Arithmetic.FiniteIsometries.AtOdd
open scoped NumberField.AdeleRing
attribute [local instance] Hermitian.PrimeTopology.field Hermitian.PrimeTopology.charZero
  LocalInertia.closureNorm LocalInertia.ultra
variable (P : FrobeniusPlaces F) {v : HeightOneSpectrum (𝓞 F)}
local notation "Kᵥ" => v.adicCompletion F
local notation "Ω" => AlgebraicClosure (v.adicCompletion F)


namespace FrobeniusPlaces

def wildGroup (w : Pl) : Subgroup (Galois F) :=
  (LocalInertia.wild (w.adicCompletion F)).map (P.decomposition w)

def inertiaGroup (w : Pl) : Subgroup (Galois F) :=
  (LocalInertia.inertia (w.adicCompletion F)).map (P.decomposition w)

def arithmetic : Prop :=
  ∀ w : Pl, ∀ x : AlgebraicClosure (w.adicCompletion F), ‖x‖ ≤ 1 →
    ‖P.lift w x - x ^ w.asIdeal.absNorm‖ < 1

theorem wild_closed (w : Pl) : IsClosed (P.wildGroup w : Set (Galois F)) :=
  (LocalInertia.wild_closed.isCompact.image (P.decomposition_continuous w)).isClosed

theorem norm_natural {p : ℕ} (hp : p.Prime) (over : (p : 𝓞 F) ∈ v.asIdeal)
    (n : ℕ) (hn : ¬ p ∣ n) : ‖(n:Kᵥ)‖ = 1 := by
  let k := (𝓞 F) ⧸ v.asIdeal
  have zero : (p : k) = 0 := by rw [← map_natCast (Ideal.Quotient.mk v.asIdeal)]; exact
    Ideal.Quotient.eq_zero_iff_mem.mpr over
  have prime : ringChar k = p :=
    (Nat.dvd_prime hp).mp ((ringChar.spec k p).mp zero) |>.resolve_left (CharP.char_is_prime k (ringChar k)).ne_one
  refine le_antisymm (norm_natCast_le_one _ _) (le_of_not_gt fun h => hn ?_)
  have mem : (n : 𝓞 F) ∈ v.asIdeal := by
    apply (FinitePlace.norm_lt_one_iff_mem F v _).mp
    change ‖algebraMap F Kᵥ (algebraMap (𝓞 F) F (n : 𝓞 F))‖ < 1
    rwa [map_natCast,map_natCast]
  rw [← prime,← ringChar.spec,← map_natCast (Ideal.Quotient.mk v.asIdeal)]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr mem

theorem wild_powers (w : Pl) (p : ℕ) (hp : p.Prime) (over : (p : 𝓞 F) ∈ w.asIdeal)
    (N : OpenNormalSubgroup (P.wildGroup w)) :
    ∃ n : ℕ, N.toOpenSubgroup.toSubgroup.index = p^n :=
  LocalInertia.wild_index (P.decomposition w) (P.decomposition_continuous w)
    hp (norm_natural hp over) N

end FrobeniusPlaces

end
end ACSP.FiniteIdeles
