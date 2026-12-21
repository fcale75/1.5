import ACSP.DegreeOneInverse
import ACSP.DegreeOneEmbeddings
import ACSP.FiniteCharacterOrbits

/-! # The bound two using only two inverted primes of the ambient group -/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel NumberField IsDedekindDomain
open Auxiliary Kernel Sp
attribute [local instance] Regular.normed Regular.algebra Regular.complete Regular.conjugation
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
noncomputable section

theorem TrivialAbAway.orbits {ι R : Type} [Group R] {N : LocalGroups ι}
    {δ : R →* N.H} {v : ι} (h : TrivialAbAway δ v) : FiniteOrbitsAway δ v := by
  have := (N.factor v).normal
  obtain ⟨W,cw,sub⟩ := h
  apply AbelianAway.orbits
  refine ⟨W,cw,?_⟩
  intro a x
  apply (QuotientGroup.eq_one_iff _).mp
  exact sub.elim _ _

namespace FiniteIsometries
variable {F D I : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] [Fintype I] [DecidableEq I] (B : QuaternionModel F D) (d : I → Fˣ)
local notation "Pl" => HeightOneSpectrum (𝓞 F)

/-- The two places need not be split in the same quadratic subfield of D.
The first is also used for the restriction to the plane. -/
def TwoSplitPlaces : Prop :=
  ∃ (p : ℕ) (_ : Fact p.Prime) (x : Place B ℚ_[p]), p ≠ 2 ∧
    TrivialAbAway (diagonal B d) x.prime ∧
    ∃ (q : ℕ) (_ : Fact q.Prime) (w : Pl), q ≠ 2 ∧
      Nonempty (GroupSp I ℚ_[q] ≃ₜ* (groups B d).G w) ∧
      TrivialAbAway (diagonal B d) w ∧ (p-1).gcd (q-1) ∣ 2

theorem two_split_places [IsTotallyReal F]
    (h : ∀ᶠ v in cofinite, AtOdd.degreeOne v → TrivialAbAway (diagonal B d) v) :
    TwoSplitPlaces B d := by
  obtain ⟨p,hp,gt,_,x,hx⟩ := (unbounded_of_degree_one B h).one 2
  have nz : p-1 ≠ 0 := by omega
  have good : ∀ᶠ v in cofinite, AtOdd.degreeOne v →
      Nonempty (HamiltonSplit.Integral B v) ∧ TrivialAbAway (diagonal B d) v :=
    ((splittings B).and h).mono fun _ a hv => ⟨a.1,a.2 hv⟩
  obtain ⟨w,hw,⟨chart,away⟩,lt,div⟩ := FiniteIdeles.degree_one_inverse good nz p
  obtain ⟨hq,f,ct,ci⟩ := hw.2.2.1
  let e : GroupSp I ℚ_[below w] ≃ₜ* (groups B d).G w :=
    (Sp.fieldTransport I f.symm ci ct).trans (chart.some.chart d 1)
  refine ⟨p,hp,x,gt.ne',hx,below w,hq,w,hw.2.2.2,⟨e⟩,away,?_⟩
  have a := Nat.dvd_sub ((Nat.gcd_dvd_left _ (below w-1)).trans div)
    (Nat.gcd_dvd_right (p-1) _)
  rwa [show below w + 1 - (below w - 1) = 2 by omega] at a

variable [Nonempty I]

theorem two_place_dichotomy
    (U : OpenSubgroup (groups B d).H) (cp : IsCompact (U : Set (groups B d).H))
    (places : TwoSplitPlaces B d)
    (invariance : ∀ (p : ℕ) [Fact p.Prime] (x : Place B ℚ_[p]),
      FiniteOrbitsAway (diagonal B d) x.prime → PrimeInvariance (diagonal B d) U)
    {S : Type} [Group S] (α : S ≃* (B.hermitian d).group) :
    AbelianDichotomy (diagonal B d) (congruence ((diagonal B d).comp α.toMonoidHom) U cp).ker := by
  have := second B d U cp
  obtain ⟨p,hp,x,op,hx,q,hq,w,oq,⟨e⟩,hw,gcd⟩ := places
  have h := invariance p x hx.orbits
  have := h.perfect
  obtain ⟨V,cv,sv⟩ := hx
  obtain ⟨W,cw,sw⟩ := hw
  have left := h.dvd_at_split cp op ((factors B d).chart x) V cv
  have right := h.dvd_at_split cp oq e W cw
  dsimp only at left right
  rw [Nat.card_eq_one_iff_unique.mpr ⟨sv,⟨0⟩⟩,one_mul] at left
  rw [Nat.card_eq_one_iff_unique.mpr ⟨sw,⟨0⟩⟩,one_mul] at right
  have dvd := (Nat.dvd_gcd left right).trans gcd
  rw [h.card_characters cp] at dvd
  apply abelian_dichotomy _ U cp α h.dense dvd
  intro ℓ prime
  obtain ⟨k,f,c,v⟩ := h.vanish ℓ prime
  exact ⟨k,f,c,invariant_in_coordinates _ U cp α v⟩

end FiniteIsometries
end
end ACSP.Arithmetic
