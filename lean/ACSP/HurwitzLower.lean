import ACSP.HurwitzFormula
import ACSP.HurwitzSupport

/-! # Dimension bounds from the point-mass formula at 3 and 5

The binary basis vectors b i are the even point masses multiplied
by the successive powers of the coefficient generator, starting
with b 0 = δ₀. Only their forward actions enter the hypotheses.
-/
namespace ACSP.Hurwitz.Formula
open Machine Words Module groupCohomology CubicDescent CentralRestriction
noncomputable section
variable {k : Type} [Field k] [CharP k 2] {V : Rep.{0} k H} (p : ℕ) (b : ℕ → V)

def decode (x : ℕ) : V :=
  ∑ i ∈ Finset.range (count p), if x.testBit i then b i else 0

omit [CharP k 2] in
theorem decode_single (i : ℕ) (hi : i < count p) : decode p b (2^i) = b i := by
  simp [decode,Nat.testBit_two_pow,hi]

theorem decode_add (x y : ℕ) :
    decode p b (x ^^^ y) = decode p b x + decode p b y := by
  unfold decode
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.testBit_xor]
  have e : b i + b i = 0 := by
    rw [← two_smul k,show (2 : k) = 0 from CharP.cast_eq_zero k 2,zero_smul]
  cases x.testBit i <;> cases y.testBit i <;> simp [e]

omit [CharP k 2] in
theorem decode_trim (x : ℕ) : decode p b (x &&& (2^(count p)-1)) = decode p b x := by
  apply Finset.sum_congr rfl
  intro i hi
  simp [Finset.mem_range.mp hi]

theorem columns (prime : p = 3 ∨ p = 5)
    (formula : ∀ (g : Bool) i, i < count p →
      V.ρ (if g then B else A) (b i) = decode p b (Formula.column p g i)) :
    Columns V (decode p b) (data p) (count p) := by
  refine ⟨decode_add p b,decode_trim p b,?_,?_⟩
  · intro i hi
    have e := column_eq p prime false i hi
    change act (data p).logWidth (data p).a (2^i) = _ at e
    rw [e,decode_single p b i hi]
    exact (formula false i hi).symm
  intro i hi
  have e := column_eq p prime true i hi
  change act (data p).logWidth (data p).b (2^i) = _ at e
  rw [e,decode_single p b i hi]
  exact (formula true i hi).symm

omit [CharP k 2] in
theorem origin (prime : p = 3 ∨ p = 5) (e : V →ₗ[k] k)
    (unit : e (b 0) = 1) (away : ∀ i < count p, degree p ≤ i → e (b i) = 0) :
    e (decode p b (data p).shift) = 1 := by
  have digits : (data p).shift &&& (2^(degree p)-1) = 1 ∧
      0 < degree p ∧ 0 < count p := by
    rcases prime with rfl|rfl <;> decide +kernel
  have bit (i : ℕ) (hi : i < degree p) : (data p).shift.testBit i = decide (0 = i) := by
    have a := congrArg (fun x : ℕ => x.testBit i) digits.1
    change ((data p).shift &&& (2^(degree p)-1)).testBit i = ((2:ℕ)^0).testBit i at a
    rw [Nat.testBit_and,Nat.testBit_two_pow_sub_one,decide_eq_true hi,Bool.and_true,
      Nat.testBit_two_pow] at a
    exact a
  rw [decode,map_sum,Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr digits.2.2)]
  · simp [bit 0 digits.2.1,unit]
  intro i hi ne
  by_cases small : i < degree p
  · simp [bit i small,Ne.symm ne]
  split
  · exact away _ (Finset.mem_range.mp hi) (by omega)
  exact map_zero _

variable {N : Subgroup H} [N.Normal]
    [FiniteDimensional F (Characters N)]

theorem level_bounds {I : Type} [Fintype I] (basis : Basis I k V) (o : I)
    (orb : Orbits basis o) (prime : p = 3 ∨ p = 5)
    (formula : ∀ (g : Bool) i, i < count p →
      V.ρ (if g then B else A) (b i) = decode p b (Formula.column p g i))
    (size : 2 * Fintype.card I = p^3 + 1)
    (triv : ∀ n : N, ∀ v : V, V.ρ n.val v = v)
    (z : H) (central : ∀ g, z*g*z⁻¹*g⁻¹ ∈ N)
    (t : k) (nz : t ≠ 0) (ne : t ≠ 1) (scalar : ∀ v : V, V.ρ z v = t • v)
    (e : V →ₗ[k] k) (atZero : ∀ v, e v = basis.repr v o)
    (same : ∀ v, e (V.ρ A v) = e (V.ρ B v))
    (J : Subgroup H) [J.Normal] (moves : ∃ g ∈ J, ∃ v, V.ρ g v ≠ v)
    (C : Submodule F (Characters N))
    (fixed : ∀ a ∈ C, ∀ g ∈ J, ∀ n : N, a (.ofMul (conjugate N g n)) = a (.ofMul n))
    (unit : e (b 0) = 1) (away : ∀ i < count p, degree p ≤ i → e (b i) = 0) :
    p^3 + 1 ≤ finrank F (H1 (Rep.trivial F N F)) ∧
    p^3 - 1 ≤ finrank F (Characters N ⧸ C) := by
  have : FiniteDimensional k V := Module.Finite.of_basis basis
  have dim : 2 * finrank k V = p^3 + 1 := by rw [finrank_eq_card_basis basis,size]
  have hit : ∀ U, stable V U → (∃ u ∈ U, e u ≠ 0) → U = ⊤ := by
    rintro U inv ⟨x,hx,h⟩
    rw [atZero] at h
    exact Words.full orb inv ⟨x,hx,h⟩
  have ok : checks (data p) (count p) = true ∧ (data p).valid = true := by
    rcases prime with rfl|rfl
    · exact ⟨three_checks,three_valid⟩
    exact ⟨five_checks,five_valid⟩
  have actn := of_columns V _ _ _ (columns p b prime formula) ok.1
  refine small_ranks p dim triv z central t nz ne scalar e same hit
    (fun _ inv => codimension orb inv) J moves C fixed
    (assignment V (data p) (decode p b)) (closes V _ _ actn ok.2) ?_
  change e 0 ≠ e (decode p b (data p).shift)
  rw [map_zero,origin p b prime e unit away]
  exact zero_ne_one

end
end ACSP.Hurwitz.Formula
