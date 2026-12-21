import ACSP.UnitPowerTest
import ACSP.ExceptionalUnits

/-! # Principal units have no finite quotient of order divisible by a different prime -/
namespace ACSP.TwoLines
noncomputable section
variable {p : ℕ} [Fact p.Prime]
open IsLocalRing Polynomial

namespace Exceptional
variable {R : Type} [CommRing R] [IsLocalRing R]

def modPrime (R : Type) [CommRing R] [IsLocalRing R] : Rˣ →* (ResidueField R)ˣ :=
  Units.map (residue R).toMonoidHom

theorem principal (x : Rˣ) : x ∈ (modPrime R).ker ↔ residue R x.val = 1 :=
  ⟨fun h => congrArg Units.val (MonoidHom.mem_ker.mp h),
    fun h => MonoidHom.mem_ker.mpr (Units.ext h)⟩

theorem principal_power [HenselianRing R (maximalIdeal R)] (good : (p : ResidueField R) ≠ 0)
    (x : (modPrime R).ker) : ∃ y : (modPrime R).ker, y^p = x := by
  let f : R[X] := X^p - C x.val.val
  have nz := (Fact.out : p.Prime).ne_zero
  have root : f.eval 1 ∈ maximalIdeal R := by
    rw [← residue_eq_zero_iff]
    simp [f,(principal _).mp x.property]
  have der : IsUnit (Ideal.Quotient.mk (maximalIdeal R) (f.derivative.eval 1)) := by
    change IsUnit (residue R (f.derivative.eval 1))
    rw [isUnit_iff_ne_zero]
    simpa [f,derivative_pow] using good
  obtain ⟨y,hy,near⟩ := HenselianRing.is_henselian f (monic_X_pow_sub_C _ nz) 1 root der
  have pow : y^p = x.val.val := by simpa [Polynomial.IsRoot,f,sub_eq_zero] using hy
  have unit := (isUnit_pow_iff nz).mp (show IsUnit (y^p) by rw [pow]; exact x.val.isUnit)
  have mem : unit.unit ∈ (modPrime R).ker := by
    rw [principal,IsUnit.unit_spec]
    rwa [← residue_eq_zero_iff,map_sub,map_one,sub_eq_zero] at near
  exact ⟨⟨unit.unit,mem⟩,Subtype.ext (Units.ext pow)⟩

theorem index {G : Type} [Group G] (power : ∀ x : G, ∃ y : G, y^p = x)
    (N : Subgroup G) [N.Normal] [Finite (G ⧸ N)] : ¬ p ∣ N.index := by
  have onto : Function.Surjective (fun z : G ⧸ N => z ^ p) := by
    intro z
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective N z
    obtain ⟨y,rfl⟩ := power x
    exact ⟨QuotientGroup.mk' N y,(map_pow _ y p).symm⟩
  intro h
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' p (G := G ⧸ N) h
  have eq : x^p = (1 : G ⧸ N)^p := by rw [← hx,pow_orderOf_eq_one,one_pow]
  have one : x = 1 := (Finite.injective_iff_surjective.mpr onto) eq
  rw [one,orderOf_one] at hx
  exact (Fact.out : p.Prime).ne_one hx.symm

end Exceptional
end
end ACSP.TwoLines
