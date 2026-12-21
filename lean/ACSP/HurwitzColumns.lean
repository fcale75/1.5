import ACSP.PackedLinearity
import ACSP.HurwitzOrbitThree
import ACSP.HurwitzOrbitFive

/-! # It suffices to check the forward actions on basis vectors

The inverse matrices are checked here, including the zero padding.
A comparison with the arithmetic representation only needs the
two forward actions on the genuine binary coordinates.
-/
namespace ACSP.Hurwitz.Machine
open Words
def verify (l n m u : ℕ) : Bool :=
  (List.range (2^l)).all fun i =>
    if i < n then act l m (act l u (2^i)) == 2^i
    else act l m (2^i) == 0 && act l u (2^i) == 0

def checks (d : Data) (n : ℕ) : Bool :=
  clean d.logWidth && decide (n ≤ 2^d.logWidth) &&
  verify d.logWidth n d.a d.ai && verify d.logWidth n d.b d.bi

set_option maxRecDepth 5000 in
theorem three_checks : checks three 28 = true := by decide +kernel
set_option maxRecDepth 5000 in
theorem five_checks : checks five 252 = true := by decide +kernel

noncomputable section
variable {k : Type} [Field k] (V : Rep.{0} k H) (read : ℕ → V)

structure Columns (d : Data) (n : ℕ) : Prop where
  add : ∀ x y, read (x ^^^ y) = read x + read y
  trim : ∀ x, read (x &&& (2^n-1)) = read x
  left : ∀ i < n, read (act d.logWidth d.a (2^i)) = V.ρ A (read (2^i))
  right : ∀ i < n, read (act d.logWidth d.b (2^i)) = V.ρ B (read (2^i))

theorem linear_zero (add : ∀ x y, read (x ^^^ y) = read x + read y) : read 0 = 0 := by
  have h := add 0 0
  rw [Nat.xor_self] at h
  exact (add_left_cancel ((add_zero _).trans h)).symm

theorem forward (g : H) (l n m : ℕ) (cl : clean l = true) (le : n ≤ 2^l)
    (test : ∀ i, n ≤ i → i < 2^l → act l m (2^i) = 0) (add : ∀ x y, read (x ^^^ y) = read x + read y)
    (trim : ∀ x, read (x &&& (2^n-1)) = read x)
    (col : ∀ i < n, read (act l m (2^i)) = V.ρ g (read (2^i))) :
    ∀ x, read (act l m x) = V.ρ g (read x) := by
  have zero := linear_zero V read add
  have z : act l m 0 = 0 := by
    have h := act_xor l cl m 0 0
    rwa [Nat.xor_self,Nat.xor_self] at h
  intro x
  have pad : read (x &&& (2^(2^l : ℕ)-1)) = read x := by
    rw [← trim (x &&& _),← trim x,Nat.and_assoc]
    have e : (2^(2^l : ℕ)-1) &&& (2^n-1) = 2^n-1 := by
      rw [Nat.and_comm]
      exact Nat.and_two_pow_sub_one_of_lt_two_pow
        (lt_of_lt_of_le (Nat.sub_lt (by positivity) (by decide)) (Nat.pow_le_pow_right (by decide) le))
    rw [e]
  rw [← pad,← truncate l m x]
  refine by_columns (fun i => read (act l m i) = V.ρ g (read i)) ?_ ?_ (2^l) ?_ _
    (by rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by positivity))
  · intro y w hy hw
    rw [act_xor l cl,add,add,map_add,hy,hw]
  · rw [z,zero,map_zero]
  intro i hi
  by_cases small : i < n
  · exact col i small
  have t := test i (by omega) hi
  have e : (2^i : ℕ) &&& (2^n-1) = 0 := by
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 (by omega))
  rw [t,← trim (2^i),e,zero,map_zero]

theorem both (g : H) (l n m u : ℕ) (cl : clean l = true) (le : n ≤ 2^l)
    (test : verify l n m u = true) (add : ∀ x y, read (x ^^^ y) = read x + read y)
    (trim : ∀ x, read (x &&& (2^n-1)) = read x)
    (col : ∀ i < n, read (act l m (2^i)) = V.ρ g (read (2^i))) :
    (∀ x, read (act l m x) = V.ρ g (read x)) ∧
    (∀ x, read (act l u x) = V.ρ g⁻¹ (read x)) := by
  have z (i : ℕ) (lo : n ≤ i) (hi : i < 2^l) : act l m (2^i) = 0 ∧ act l u (2^i) = 0 := by
    have a := List.all_eq_true.mp test i (List.mem_range.mpr hi)
    simpa only [ite_eq_right (not_lt.mpr lo),Bool.and_eq_true,beq_iff_eq] using a
  have h := forward V read g l n m cl le (fun i lo hi => (z i lo hi).1) add trim col
  refine ⟨h,forward V read g⁻¹ l n u cl le (fun i lo hi => (z i lo hi).2) add trim ?_⟩
  intro i hi
  have t := List.all_eq_true.mp test i (List.mem_range.mpr (lt_of_lt_of_le hi le))
  simp only [ite_eq_left hi,beq_iff_eq] at t
  have e := h (act l u (2^i))
  rw [t] at e
  rw [e,← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one]
  rfl

theorem of_columns (d : Data) (n : ℕ) (h : Columns V read d n)
    (ok : checks d n = true) : Action V d read := by
  simp only [checks,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨cl,le⟩,a⟩,b⟩ := ok
  obtain ⟨ha,hi⟩ := both V read A _ _ _ _ cl le a h.add h.trim h.left
  obtain ⟨hb,hj⟩ := both V read B _ _ _ _ cl le b h.add h.trim h.right
  exact ⟨linear_zero V read h.add,h.add,ha,hi,hb,hj⟩

def data (p : ℕ) := if p = 3 then three else five
def count (p : ℕ) : ℕ := if p = 3 then 28 else 252

open Module groupCohomology CubicDescent CentralRestriction
variable [CharP k 2] [FiniteDimensional k V] {N : Subgroup H} [N.Normal]
    [FiniteDimensional F (Characters N)]

theorem lower_bounds (p : ℕ) (prime : p = 3 ∨ p = 5)
    (cols : Columns V read (data p) (count p)) (dim : 2 * finrank k V = p^3 + 1)
    (triv : ∀ n : N, ∀ v : V, V.ρ n.val v = v)
    (z : H) (central : ∀ g, z*g*z⁻¹*g⁻¹ ∈ N)
    (t : k) (nz : t ≠ 0) (ne : t ≠ 1) (scalar : ∀ v : V, V.ρ z v = t • v)
    (e : V →ₗ[k] k) (same : ∀ v, e (V.ρ A v) = e (V.ρ B v))
    (full : ∀ U, stable V U → (∃ u ∈ U, e u ≠ 0) → U = ⊤)
    (large : ∀ U, stable V U → U ≠ ⊥ → finrank k V - 1 ≤ finrank k U)
    (J : Subgroup H) [J.Normal] (moves : ∃ g ∈ J, ∃ v, V.ρ g v ≠ v)
    (C : Submodule F (Characters N))
    (fixed : ∀ a ∈ C, ∀ g ∈ J, ∀ n : N, a (.ofMul (conjugate N g n)) = a (.ofMul n))
    (origin : ∀ n : ℕ, n.testBit 0 = true → e (read n) ≠ 0) :
    p^3 + 1 ≤ finrank F (H1 (Rep.trivial F N F)) ∧
    p^3 - 1 ≤ finrank F (Characters N ⧸ C) := by
  have test : checks (data p) (count p) = true ∧
      (data p).valid = true ∧ (data p).shift.testBit 0 = true := by
    rcases prime with rfl|rfl
    · exact ⟨three_checks,three_valid,by decide +kernel⟩
    exact ⟨five_checks,five_valid,by decide +kernel⟩
  refine small_ranks p dim triv z central t nz ne scalar e same full large J moves C fixed
    (assignment V (data p) read) (closes V _ read (of_columns V read _ _ cols test.1) test.2.1) ?_
  change e 0 ≠ e (read (data p).shift)
  rw [map_zero]
  exact (origin _ test.2.2).symm

end
end ACSP.Hurwitz.Machine
