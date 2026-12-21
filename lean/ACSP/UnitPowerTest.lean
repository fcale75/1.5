import ACSP.PowerFrobenius
import ACSP.CompletedResidue
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem

/-!
# Chevalley's theorem on units from the Frobenius input

The tests can use exponent one at the selected primes. Choose
one prime for each obstructed class modulo (2n)-th powers of units.
These primes can avoid an arbitrary finite set and the primes over 2n.
-/
namespace ACSP.FiniteIdeles
open NumberField IsDedekindDomain HeightOneSpectrum Filter IsLocalRing Polynomial
noncomputable section
variable {F : Type} [Field F] [NumberField F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "U" => (𝓞 F)ˣ

theorem lift_power {R : Type} [CommRing R] [IsLocalRing R] [HenselianRing R (maximalIdeal R)]
    {m : ℕ} (hm : m ≠ 0) (unit : (m : ResidueField R) ≠ 0)
    {x : R} (hx : residue R x = 1) : ∃ y : R, y^m = x := by
  let f : R[X] := X^m - C x
  have root : f.eval 1 ∈ maximalIdeal R := by
    rw [← residue_eq_zero_iff]
    simp [f,hx]
  have der : IsUnit (Ideal.Quotient.mk (maximalIdeal R) (f.derivative.eval 1)) := by
    change IsUnit (residue R (f.derivative.eval 1))
    rw [isUnit_iff_ne_zero]
    simpa [f,derivative_pow] using unit
  obtain ⟨y,hy,_⟩ := HenselianRing.is_henselian f (monic_X_pow_sub_C _ hm) 1 root der
  exact ⟨y,by simpa [Polynomial.IsRoot,f,sub_eq_zero] using hy⟩

def unitValue (v : Pl) : U →* v.adicCompletion F :=
  (algebraMap F (v.adicCompletion F)).toMonoidHom.comp
    ((Units.coeHom F).comp (globalUnit F))

theorem local_power {v : Pl} {m : ℕ} (hm : m ≠ 0) (good : (m : 𝓞 F) ∉ v.asIdeal)
    {x : U} (near : x.val - 1 ∈ v.asIdeal) :
    ∃ y : v.adicCompletion F, y^m = unitValue v x := by
  let O := v.adicCompletionIntegers F
  have := LocalHamilton.henselian v
  have unit : (m : ResidueField O) ≠ 0 := by
    have h := mt (LocalHamilton.reduce_zero v (m : 𝓞 F)).mp good
    rwa [map_natCast] at h
  have h := (LocalHamilton.reduce_zero v _).mpr near
  rw [map_sub,map_one,sub_eq_zero] at h
  obtain ⟨y,hy⟩ := lift_power (R := O) hm unit (x := algebraMap (𝓞 F) O x.val) h
  refine ⟨y.val,?_⟩
  have e := congrArg (fun z : O => z.val) hy
  change y.val ^ m = (algebraMap (𝓞 F) (v.adicCompletionIntegers F) x.val).val at e
  rw [algebraMap_adicCompletionIntegers_apply] at e
  exact e

theorem integral_power {x : U} {n : ℕ} (hn : n ≠ 0) {b : F}
    (eq : b^n = (globalUnit F x).val) : ∃ y : U, y^n = x := by
  have int : IsIntegral (𝓞 F) b :=
    IsIntegral.of_pow (Nat.pos_of_ne_zero hn) (by rw [eq]; exact isIntegral_algebraMap)
  obtain ⟨y,hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp int
  have e : y^n = x.val := by
    apply IsFractionRing.injective (𝓞 F) F
    rw [map_pow,hy,eq]
    rfl
  have u := (isUnit_pow_iff hn).mp (show IsUnit (y^n) by rw [e]; exact x.isUnit)
  exact ⟨u.unit,Units.ext e⟩

namespace FrobeniusPlaces
variable (P : FrobeniusPlaces F) [IsTotallyReal F]

include P in
theorem obstruct {n : ℕ} (hn : n ≠ 0) (S : Set Pl) (fin : S.Finite)
    (x : U) (bad : ¬ ∃ y : U, y^n = x) :
    ∃ v ∉ S, ((2*n : ℕ) : 𝓞 F) ∉ v.asIdeal ∧
      ¬ ∃ y : v.adicCompletion F, y^(2*n) = unitValue v x := by
  by_contra! h
  have m : ((2*n : ℕ) : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ne : Ideal.span {((2*n : ℕ) : 𝓞 F)} ≠ 0 := by simpa using m
  apply bad
  obtain ⟨b,hb⟩ := P.local_global (globalUnit F x).ne_zero hn (by
    filter_upwards [fin.compl_mem_cofinite,(Ideal.finite_factors ne).compl_mem_cofinite]
      with v hv he
    exact h v hv (fun e => he (show v.asIdeal ∣ Ideal.span {((2*n : ℕ) : 𝓞 F)} by
      rw [Ideal.dvd_iff_le,Ideal.span_singleton_le_iff_mem]; exact e)))
  exact integral_power hn hb


include P in
theorem tests_away (n : ℕ) (hn : n ≠ 0) (S : Set Pl) (fin : S.Finite) :
    ∃ B : Set Pl, B.Finite ∧ Disjoint B S ∧ (∀ v ∈ B, ((2*n : ℕ) : 𝓞 F) ∉ v.asIdeal) ∧
      ∀ u : U, (∀ v ∈ B, u.val - 1 ∈ v.asIdeal) → ∃ b : U, b^n = u := by
  have ne : 2*n ≠ 0 := by omega
  let H := (powMonoidHom (2*n) : U →* U).range
  let _ : Group.FG U := Group.fg_iff_monoid_fg.mpr inferInstance
  have : H.FiniteIndex := Subgroup.finiteIndex_range_powMonoidHom_of_fg U ne
  let q := QuotientGroup.mk' H
  let bad := q '' {x : U | ¬ ∃ y : U, y^n = x}
  have witness (i : bad) : ∃ v ∉ S, ((2*n : ℕ) : 𝓞 F) ∉ v.asIdeal ∧
      ∀ u : U, q u = i.val → u.val - 1 ∉ v.asIdeal := by
    obtain ⟨x,hx,eq⟩ := i.property
    obtain ⟨v,hv,good,no⟩ := P.obstruct hn S fin x hx
    refine ⟨v,hv,good,fun u hu close => no ?_⟩
    obtain ⟨y,hy⟩ := local_power ne good close
    obtain ⟨w,hw⟩ := QuotientGroup.eq.mp (hu.trans eq.symm)
    change w^(2*n) = u⁻¹*x at hw
    refine ⟨y * unitValue v w,?_⟩
    rw [mul_pow,hy,← map_pow,← map_mul,hw,mul_inv_cancel_left]
  choose v outside good fails using witness
  refine ⟨Set.range v,Set.finite_range _,Set.disjoint_left.mpr ?_,?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact outside i
  · rintro _ ⟨i,rfl⟩
    exact good i
  intro u close
  by_contra h
  let i : bad := ⟨q u,u,h,rfl⟩
  exact fails i u rfl (close (v i) ⟨i,rfl⟩)

include P in
theorem chevalley : Chevalley F := by
  intro p n hn
  obtain ⟨B,fin,away,_,test⟩ := P.tests_away n hn {p} (Set.finite_singleton _)
  refine ⟨B,fin,fun h => Set.disjoint_left.mp away h rfl,1,?_⟩
  intro u near
  obtain ⟨b,hb⟩ := test u fun v hv => by simpa only [pow_one] using near v hv
  exact ⟨b,hb.symm⟩

end FrobeniusPlaces
end
end ACSP.FiniteIdeles
