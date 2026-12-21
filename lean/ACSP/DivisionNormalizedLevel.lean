import ACSP.DivisionNumericalDepth

/-! # Comparing the integral level on Dˣ with the depth of a local factor

For D of degree two, level n means a fixed vector under the subgroup
1 + P_D^(n+1). The reduced norm valuation on P_D is at least one.
We use this valuation to describe the subgroup, including the identity. -/
namespace ACSP.OddDivision
open NumberField IsDedekindDomain HeightOneSpectrum Hermitian Hermitian.QuaternionModel
open WithZero ClassSet Weil
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
noncomputable section
variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
    {D : Type} [NormedDivisionRing D] [StarRing D] [Algebra (v.adicCompletion F) D]
    (C : QuaternionModel (v.adicCompletion F) D) {k : Type} [Field k]
    {E : Type} [AddCommGroup E] [Module k E] (τ : Dˣ →* E ≃ₗ[k] E)

def divisionLevels : Set ℕ :=
  {n | ∃ x : E, x ≠ 0 ∧ ∀ u : Dˣ,
    Valued.v (C.nrd (u.val - 1)) ≤ exp (-(n:ℤ) - 1) → τ u x = x}

theorem divisionLevels_iff (n : ℕ) :
    n ∈ divisionLevels C τ ↔ (n:ℚ) / 2 ∈ depthSet C τ := by
  constructor
  · rintro ⟨x,nx,hx⟩
    refine ⟨by positivity,x,nx,?_⟩
    rintro u ⟨j,hj,gt⟩
    have lt : n < j := by exact_mod_cast (show (n:ℚ) < j by linarith)
    apply hx
    rw [hj,exp_le_exp]
    omega
  rintro ⟨_,x,nx,hx⟩
  refine ⟨x,nx,?_⟩
  intro u h
  by_cases e : u = 1
  · rw [e,map_one]; rfl
  have nz := Valued.v.ne_zero_iff.mpr
    (mt (C.nrd_eq_zero (u.val - 1)).mp (sub_ne_zero.mpr (fun h => e (Units.ext h))))
  let m := log (Valued.v (C.nrd (u.val-1)))
  have eq : Valued.v (C.nrd (u.val-1)) = exp m := (exp_log nz).symm
  rw [eq,exp_le_exp] at h
  apply hx
  refine ⟨(-m).toNat,?_,?_⟩
  · rw [eq,exp_inj]; omega
  have lt : (n:ℚ) < ((-m).toNat : ℚ) := by
    exact_mod_cast (show n < (-m).toNat by omega)
  linarith

theorem least_division_level {d : ℚ} (least : IsLeast (depthSet C τ) d) :
    ∃ n : ℕ, IsLeast (divisionLevels C τ) n ∧ d = (n:ℚ)/2 := by
  let n := ⌊2*d⌋₊
  have nonneg : 0 ≤ d := least.1.1
  have low : (n:ℚ) ≤ 2*d := Nat.floor_le (by positivity)
  have fix : (n:ℚ) / 2 ∈ depthSet C τ := by
    obtain ⟨_,x,nx,hx⟩ := least.1
    refine ⟨by positivity,x,nx,?_⟩
    rintro u ⟨j,hj,gt⟩
    have lt : n < j := by exact_mod_cast (show (n:ℚ) < j by linarith)
    exact hx u ⟨j,hj,(Nat.floor_lt (by positivity : 0 ≤ 2*d)).mp lt⟩
  have eq : d = (n:ℚ)/2 := by linarith [least.2 fix]
  refine ⟨n,⟨(divisionLevels_iff C τ n).mpr fix,?_⟩,eq⟩
  intro j hj
  have h := least.2 ((divisionLevels_iff C τ j).mp hj)
  exact_mod_cast (show (n:ℚ) ≤ j by linarith)

end
end ACSP.OddDivision
