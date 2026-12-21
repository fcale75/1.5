import ACSP.AbelianSplitBound
import ACSP.InvariantGlobalOrder
import ACSP.AbelianDichotomy

/-! # The bound two using only abelianizations after inversion -/
namespace ACSP.Arithmetic
open Kernel Filter
noncomputable section

def TrivialAbAway {ι R : Type} [Group R] {N : LocalGroups ι} (δ : R →* N.H) (v : ι) : Prop :=
  letI := (N.factor v).normal
  let H := (N.factor v).incl.range
  ∃ W : OpenSubgroup N.H, IsCompact (W : Set N.H) ∧
    Subsingleton (Ab (p ((QuotientGroup.mk' H).comp δ) (awayLevel W H)).ker)

namespace FiniteIsometries
open Topology Filter Hermitian Hermitian.QuaternionModel Kernel NumberField IsDedekindDomain
open AtOdd Sp
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper

variable {F D I : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] [Fintype I] [DecidableEq I] (B : QuaternionModel F D) (d : I → Fˣ)
local notation "Pl" => HeightOneSpectrum (𝓞 F)

set_option maxHeartbeats 900000 in
theorem degree_one_abelian_bound [IsTotallyReal F] [Nonempty I]
    (U : OpenSubgroup (groups B d).H) (cp : IsCompact (U : Set (groups B d).H))
    (h : PrimeInvariance (diagonal B d) U)
    (higher : ∀ᶠ v : Pl in cofinite, AtOdd.degreeOne v → TrivialAbAway (diagonal B d) v) :
    Nat.card (Ab (congruence (diagonal B d) U cp).ker) ∣ 2 := by
  have := second B d U cp
  apply FiniteIdeles.degree_one_divisor (F := F)
  filter_upwards [splittings B,Counting.avoids_almost (F := F) (Set.finite_Iic 2),higher]
    with v chart gt trivial
  intro hv
  obtain ⟨W,cw,sub⟩ := trivial hv
  obtain ⟨hp,f,ct,ci⟩ := hv.2.2.1
  let e : GroupSp I ℚ_[below v] ≃ₜ* (groups B d).G v :=
    (Sp.fieldTransport I f.symm ci ct).trans (chart.some.chart d 1)
  have dvd := h.dvd_at_split cp (lt_of_not_ge gt).ne' e W cw
  dsimp only at dvd
  rw [Nat.card_eq_one_iff_unique.mpr ⟨sub,⟨0⟩⟩,one_mul] at dvd
  rw [norm_prime,hv.2.1,pow_one]
  exact dvd

set_option maxHeartbeats 1100000 in
theorem degree_one_dichotomy [IsTotallyReal F] [Nonempty I]
    (U : OpenSubgroup (groups B d).H) (cp : IsCompact (U : Set (groups B d).H))
    (h : PrimeInvariance (diagonal B d) U)
    (higher : ∀ᶠ v : Pl in cofinite, AtOdd.degreeOne v → TrivialAbAway (diagonal B d) v)
    {S : Type} [Group S] (α : S ≃* (B.hermitian d).group) :
    AbelianDichotomy (diagonal B d) (congruence ((diagonal B d).comp α.toMonoidHom) U cp).ker := by
  have := second B d U cp
  have := h.perfect
  have dvd := degree_one_abelian_bound B d U cp h higher
  rw [h.card_characters cp] at dvd
  apply abelian_dichotomy _ U cp α h.dense dvd
  intro ℓ hp
  obtain ⟨k,f,c,v⟩ := h.vanish ℓ hp
  exact ⟨k,f,c,invariant_in_coordinates _ U cp α v⟩

end FiniteIsometries
end
end ACSP.Arithmetic
