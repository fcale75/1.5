import ACSP.InertiaPlaces
import ACSP.DivisionReduction

/-! # Tame inertia on a graded piece

The residue of g(x)/x detects the action on the graded piece of
valuation v(x). Inertia acts there by a character. Its common kernel
over all valuations is precisely wild inertia.
-/
namespace ACSP.LocalInertia
open OddDivision IsUltrametricDist
open scoped commutatorElement
noncomputable section
variable {K : Type} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
attribute [local instance] LocalInertia.closureNorm LocalInertia.ultra
local notation "Ω" => AlgebraicClosure K
local notation "G" => Gal(AlgebraicClosure K/K)
local notation "O" => OddDivision.order (AlgebraicClosure K)
local notation "k" => O ⧸ smallIdeal (AlgebraicClosure K)
local notation "red" => Ideal.Quotient.mk (smallIdeal (AlgebraicClosure K))

def ratio (g : G) (x : Ω) : O :=
  ⟨g x / x,by
    change ‖g x / x‖ ≤ 1
    rw [norm_div,norm_act]
    by_cases hx : x = 0
    · simp [hx]
    rw [div_self (norm_ne_zero_iff.mpr hx)]⟩

def symbol (g : G) (x : Ω) : k := red (ratio g x)

theorem symbol_eq {g h : G} {x : Ω} (nx : x ≠ 0) :
    symbol g x = symbol h x ↔ ‖g x - h x‖ < ‖x‖ := by
  rw [symbol,symbol,Ideal.Quotient.eq]
  change ‖g x / x - h x / x‖ < 1 ↔ _
  rw [← sub_div,norm_div,div_lt_one (norm_pos_iff.mpr nx)]

theorem symbol_one {x : Ω} (nx : x ≠ 0) : symbol (1:G) x = 1 := by
  have eq : ratio (1:G) x = 1 := Subtype.ext (div_self nx)
  rw [symbol,eq,map_one]

theorem symbol_mul {g : G} (hg : g ∈ inertia K) (h : G) (x : Ω) :
    symbol (g*h) x = symbol g x * symbol h x := by
  unfold symbol
  rw [← map_mul,Ideal.Quotient.eq]
  change ‖g (h x) / x - g x / x * (h x / x)‖ < 1
  have le : ‖h x / x‖ ≤ 1 := (ratio h x).property
  have eq : g (h x) / x = g x / x * g (h x / x) := by
    by_cases z : x = 0
    · simp [z]
    rw [map_div₀]
    have nz := (map_ne_zero_iff g g.injective).mpr z
    field_simp
  rw [eq,← mul_sub,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (show ‖g x / x‖ ≤ 1 from (ratio g x).property)).trans_lt (hg _ le)

theorem symbol_pow {g : G} (hg : g ∈ inertia K) {x : Ω} (nx : x ≠ 0) (n : ℕ) :
    symbol (g^n) x = (symbol g x)^n := by
  induction n with
  | zero => rw [pow_zero,pow_zero,symbol_one nx]
  | succ n ih => rw [pow_succ',pow_succ',symbol_mul hg,ih]

theorem wild_of_symbols {g h : G} (eq : ∀ x : Ω, x ≠ 0 → symbol g x = symbol h x) :
    g*h⁻¹ ∈ wild K := by
  intro x hx
  obtain ⟨y,rfl⟩ := h.surjective x
  have ny : y ≠ 0 := (map_ne_zero_iff _ h.injective).mp hx
  change ‖g (h.symm (h y)) - h y‖ < ‖h y‖
  rw [AlgEquiv.symm_apply_apply,norm_act]
  exact (symbol_eq ny).mp (eq y ny)

theorem inertia_commutator {g h : G} (hg : g ∈ inertia K) (hh : h ∈ inertia K) :
    ⁅g,h⁆ ∈ wild K := by
  rw [commutatorElement_def,show g*h*g⁻¹*h⁻¹ = (g*h)*(h*g)⁻¹ by group]
  apply wild_of_symbols
  intro x _
  rw [symbol_mul hg,symbol_mul hh,mul_comm]

theorem symbol_norm {g : G} (hg : g ∈ inertia K) {x y : Ω}
    (nx : x ≠ 0) (eq : ‖y‖ = ‖x‖) : symbol g y = symbol g x := by
  have ny := norm_ne_zero_iff.mp (eq.trans_ne (norm_ne_zero_iff.mpr nx))
  have e : ‖y / x‖ = 1 := by rw [norm_div,eq,div_self (norm_ne_zero_iff.mpr nx)]
  have small : ‖g (y/x) - y/x‖ < 1 := hg _ e.le
  rw [symbol,symbol,Ideal.Quotient.eq]
  change ‖g y / y - g x / x‖ < 1
  have nz := (map_ne_zero_iff g g.injective).mpr nx
  have h : g y / y - g x / x = (g (y/x) - y/x) * (g x / y) := by
    rw [map_div₀]
    field_simp
  rw [h,norm_mul,norm_div,norm_act,eq,div_self (norm_ne_zero_iff.mpr nx),mul_one]
  exact small

theorem tame_power {g : G} (hg : g ∈ inertia K) (f : G) {q : ℕ}
    (frob : ∀ x : Ω, ‖x‖ ≤ 1 → ‖f x - x ^ q‖ < 1) :
    f*g*f⁻¹*(g^q)⁻¹ ∈ wild K := by
  apply wild_of_symbols
  intro y ny
  obtain ⟨x,rfl⟩ := f.surjective y
  have nx := (map_ne_zero_iff f f.injective).mp ny
  rw [symbol_pow hg ny,symbol_norm hg nx (norm_act f x),symbol,symbol,← map_pow,Ideal.Quotient.eq]
  change ‖f (g (f.symm (f x))) / f x - (g x / x)^q‖ < 1
  rw [AlgEquiv.symm_apply_apply,← map_div₀]
  exact frob _ (ratio g x).property

end
end ACSP.LocalInertia
