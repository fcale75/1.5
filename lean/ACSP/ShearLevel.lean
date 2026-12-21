import ACSP.ShearTrace
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.LocallyConstant.Basic

/-!
# A single compact set of shear differences, independent of the depth

The compact set can be chosen before projecting the vector. Both the
disappearance of the error term under the character and fixation by a
smooth stabilizer hold uniformly for X in the integral matrices.
-/
namespace ACSP.Shear
open Matrix Filter Topology
open scoped Matrix

variable {P : Type*} [Field P] [TopologicalSpace P] [IsTopologicalRing P]
    {t : P} {K : Set (Mat P)}

def diff (t : P) (n : ℕ) (A X : Mat P) :=
  g t n X * Z t n A * (g t n X)ᵀ - Z t n A

theorem bounded (ht : t ≠ 0) (lim : Tendsto (fun n : ℕ => t^n) atTop (𝓝 0))
    (compact : IsCompact K) (A : Mat P) :
    ∃ B : Set (Mat P), IsCompact B ∧ ∀ n, ∀ X ∈ K, diff t n A X ∈ B := by
  let f := fun p : P × Mat P =>
    (2*t)⁻¹ • (p.2 * A + A * p.2ᵀ) + (p.1 * (2:P)⁻¹) • (p.2 * A * p.2ᵀ)
  have cont : Continuous f := by unfold f; fun_prop
  refine ⟨_,(lim.isCompact_insert_range.prod compact).image cont,fun n X hX => ?_⟩
  refine ⟨(t^n,X),⟨Set.mem_insert_of_mem _ ⟨n,rfl⟩,hX⟩,?_⟩
  rw [diff,difference ht,div_eq_mul_inv]

omit [IsTopologicalRing P] in
theorem uniform {Y : Type*} [TopologicalSpace Y] {f : P × Mat P → Y}
    (cont : Continuous f) (lim : Tendsto (fun n : ℕ => t^n) atTop (𝓝 0))
    (compact : IsCompact K) {U : Set Y} (op : IsOpen U) (inside : ∀ X ∈ K, f (0,X) ∈ U) :
    ∀ᶠ n : ℕ in atTop, ∀ X ∈ K, f (t^n,X) ∈ U := by
  have sub : ({0} : Set P) ×ˢ K ⊆ f ⁻¹' U := by
    rintro ⟨x,X⟩ ⟨(rfl : x = 0),hx⟩
    exact inside _ hx
  obtain ⟨u,v,hu,_,zero,subK,p⟩ :=
    generalized_tube_lemma isCompact_singleton compact (op.preimage cont) sub
  exact (lim.eventually (hu.eventually_mem (zero (Set.mem_singleton 0)))).mono
    (fun _ hn X hX => p (show (_,X) ∈ u ×ˢ v from ⟨hn,subK hX⟩))

theorem stabilizer (lim : Tendsto (fun n : ℕ => t^n) atTop (𝓝 0))
    (compact : IsCompact K) {U : Set (Mat P)} (op : IsOpen U) (one : 1 ∈ U) :
    ∀ᶠ n : ℕ in atTop, ∀ X ∈ K, g t n X ∈ U := by
  let f := fun p : P × Mat P => (1 : Mat P) + (p.1*t) • p.2
  have cont : Continuous f := by unfold f; fun_prop
  simpa only [g,f,pow_succ] using
    uniform cont lim compact op (fun _ _ => by simpa [f] using one)

theorem character [NeZero (2 : P)] {a b : P} (ha : a ≠ 0) (hb : b ≠ 0)
    (ht : t ≠ 0) (lim : Tendsto (fun n : ℕ => t^n) atTop (𝓝 0))
    (compact : IsCompact K) (c : P) {L : Type*} [Group L] (ψ : P → L)
    (smooth : IsLocallyConstant ψ) (add : ∀ x y, ψ (x+y) = ψ x * ψ y) :
    ∀ᶠ n : ℕ in atTop, ∀ X ∈ K,
      ψ (trace (D a b c * diff t n (R a b) X)) = ψ ((X 0 0 - X 1 1)/t) := by
  let f := fun p : P × Mat P =>
    (p.1 * (2:P)⁻¹) * trace (D a b c * (p.2 * R a b * p.2ᵀ))
  have cont : Continuous f := by unfold f; fun_prop
  have zero : ψ 0 = 1 := by
    have e := add 0 0
    rw [zero_add] at e
    exact (mul_left_cancel ((mul_one (ψ 0)).trans e)).symm
  have u := uniform cont lim compact (smooth.isOpen_fiber 1)
    (fun _ _ => by simp [f,zero])
  filter_upwards [u] with n h X hX
  have e : ψ (f (t^n,X)) = 1 := h X hX
  rw [diff,pairing ha hb ht,add,div_eq_mul_inv (t^n),show
    _ * trace (D a b c * (X * R a b * Xᵀ)) = f (t^n,X) from rfl,e,mul_one]

end ACSP.Shear
