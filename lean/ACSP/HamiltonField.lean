import ACSP.HamiltonValuation
import Mathlib.RingTheory.Localization.Integer

/-! Passing the norm criterion to the local field and treating odd primes. -/
namespace ACSP.LocalHamilton
open IsLocalRing IsDiscreteValuationRing
open scoped Quaternion nonZeroDivisors
noncomputable section
variable (R K : Type) [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]

omit [IsDomain R] in
theorem fraction : Anisotropic K ↔ Anisotropic R := by
  classical
  let φ := algebraMap R K
  have inj : Function.Injective φ := IsFractionRing.injective R K
  have zero {r : R} (h : φ r = 0) : r = 0 := inj (h.trans (map_zero φ).symm)
  constructor
  · intro h a b c d e
    have eq := congrArg φ e
    rw [map_add,map_mul,map_ofNat,binary_map,binary_map,map_zero] at eq
    obtain ⟨x,y,z,w⟩ := h _ _ _ _ eq
    exact ⟨zero x,zero y,zero z,zero w⟩
  intro h a b c d e
  obtain ⟨w,hw⟩ := IsLocalization.exist_integer_multiples_of_finset R⁰ ({a,b,c,d} : Finset K)
  have nw : φ w.val ≠ 0 := (IsLocalization.map_units K w).ne_zero
  have clear (x : K) (hx : x ∈ ({a,b,c,d} : Finset K)) : ∃ u, φ u = φ w.val * x := by
    rw [← Algebra.smul_def]
    exact hw x hx
  obtain ⟨a',ha⟩ := clear a (by simp)
  obtain ⟨b',hb⟩ := clear b (by simp)
  obtain ⟨c',hc⟩ := clear c (by simp)
  obtain ⟨d',hd⟩ := clear d (by simp)
  have eq : binary a' b' + 2 * binary c' d' = 0 := by
    apply zero
    rw [map_add,map_mul,map_ofNat,binary_map,binary_map,ha,hb,hc,hd,binary_scale,binary_scale]
    linear_combination (φ w.val)^2 * e
  obtain ⟨rfl,rfl,rfl,rfl⟩ := h _ _ _ _ eq
  simp only [map_zero,eq_comm (a := (0:K)),mul_eq_zero,nw,false_or] at ha hb hc hd
  exact ⟨ha,hb,hc,hd⟩

variable [CharZero K]

theorem at_two [IsDiscreteValuationRing R] [CharZero R] [HenselianRing R (maximalIdeal R)]
    [Finite (ResidueField R)] [CharP (ResidueField R) 2] {f : ℕ}
    (card : Nat.card (ResidueField R) = 2^f) :
    NoZeroDivisors ℍ[K,-1,-1] ↔ Odd (f * (addVal R 2).toNat) := by
  rw [criterion,fraction R K,integral_criterion card]

section Odd
variable [IsLocalRing R] [HenselianRing R (maximalIdeal R)]

omit [IsDomain R] in
theorem lift_sum (two : (2 : ResidueField R) ≠ 0) (x y : ResidueField R)
    (h : x^2 + y^2 = -1) (nx : x ≠ 0) :
    ∃ a b : R, a^2 + b^2 = -1 := by
  obtain ⟨b,rfl⟩ := residue_surjective y
  obtain ⟨a,e⟩ := lift_quadratic 0 (b^2+1) x
    (by rw [map_zero,map_add,map_pow,map_one]; linear_combination h)
    (by rw [map_zero,add_zero]; exact mul_ne_zero two nx)
  exact ⟨a,b,by linear_combination e⟩

omit [IsDomain R] [IsFractionRing R K] in
theorem away_two (p : ℕ) [NeZero p] [CharP (ResidueField R) p]
    (two : (2 : ResidueField R) ≠ 0) : ¬ NoZeroDivisors ℍ[K,-1,-1] := by
  obtain ⟨x,y,h⟩ := CharP.sq_add_sq (ResidueField R) p (-1)
  rw [Int.cast_neg,Int.cast_one] at h
  have sol : ∃ a b : R, a^2 + b^2 = -1 := by
    by_cases nx : (x : ResidueField R) = 0
    · have ny : (y : ResidueField R) ≠ 0 := fun z => by simp [nx,z] at h
      exact lift_sum R two y x ((add_comm _ _).trans h) ny
    exact lift_sum R two x y h nx
  obtain ⟨a,b,eq⟩ := sol
  have e := congrArg (algebraMap R K) eq
  rw [map_add,map_pow,map_pow,map_neg,map_one] at e
  intro div
  have hz := norm_criterion.mp div (algebraMap R K a) (algebraMap R K b) 1 0 (by simp [e])
  exact one_ne_zero hz.2.2.1

end Odd
end
end ACSP.LocalHamilton
