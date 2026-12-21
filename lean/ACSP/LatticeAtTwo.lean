import ACSP.ComparisonAtTwo

/-! # The residual lattice inside the reduction modulo two

For a uniformizer π of the coefficient ring, write 2 = bπ.
Multiplication by b identifies the residue field with the elements
of O/2 killed by π. Only the injection is needed. -/
namespace ACSP.TwoLines
open Matrix
open scoped Matrix
noncomputable section
namespace LatticeAtTwo
variable {O k : Type} [CommRing O] [Field k] (σ : O →+* k)

abbrev ModTwo (O : Type) [CommRing O] := O ⧸ Ideal.span ({2} : Set O)

def modTwo (O : Type) [CommRing O] : O →+* ModTwo O :=
  Ideal.Quotient.mk (Ideal.span {2})

variable [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] [CharP k 2]

theorem residue_kernel {π : O} (hp : Irreducible π) (x : O) : σ x = 0 ↔ π ∣ x := by
  have zero : σ 2 = 0 := by rw [map_ofNat,CharTwo.two_eq_zero]
  constructor
  · intro h
    rw [← Ideal.mem_span_singleton,← hp.maximalIdeal_eq,IsLocalRing.mem_maximalIdeal]
    exact fun unit => (unit.map σ).ne_zero h
  obtain ⟨n,u,hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
    (show (2:O) ≠ 0 by norm_num) hp
  rw [hu,map_mul,map_pow] at zero
  have hπ : σ π = 0 := by
    by_contra ne
    exact mul_ne_zero ((u.isUnit.map σ).ne_zero) (pow_ne_zero n ne) zero
  rintro ⟨z,rfl⟩
  rw [map_mul,hπ,zero_mul]

theorem multiplier :
    ∃ b : O, ∀ x y, modTwo O (b*x) = modTwo O (b*y) ↔ σ x = σ y := by
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have dvd : π ∣ (2:O) := (residue_kernel σ hπ 2).mp (by rw [map_ofNat,CharTwo.two_eq_zero])
  obtain ⟨b,hb⟩ := dvd
  have nz : b ≠ 0 := by
    intro h
    rw [h,mul_zero] at hb
    exact (by norm_num : (2:O) ≠ 0) hb
  refine ⟨b,fun x y => ?_⟩
  rw [modTwo,Ideal.Quotient.eq,Ideal.mem_span_singleton,← mul_sub,hb,mul_comm π,
    mul_dvd_mul_iff_left nz,← residue_kernel σ hπ,map_sub,sub_eq_zero]

end LatticeAtTwo
end
end ACSP.TwoLines
