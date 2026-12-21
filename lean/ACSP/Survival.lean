import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.Abel

/-!
# A character surviving every refinement

For an extension with trivial kernel k, a fixed class in the quotient gives
a character by taking differences of a lift. In characteristic two, a point
detected by the character and admitting a square root in the completion gives
a witness at every level of that completion.
-/
namespace ACSP.Lift

variable {Γ M k : Type*} [Group Γ] [AddCommGroup M] [DistribMulAction Γ M]
  [AddCommGroup k]

/-- The hypotheses on a lift z in the middle of the exact sequence.
The last condition is fixedness of z modulo the copy of k. -/
structure Data (Γ : Type*) [Group Γ] [DistribMulAction Γ M] (ι : k →+ M) (z : M) : Prop where
  inj : Function.Injective ι
  trivial : ∀ (g : Γ) (a : k), g • ι a = ι a
  fixed : ∀ g : Γ, ∃ a, ι a = g • z - z

variable {ι : k →+ M} {z : M} (d : Data Γ ι z)

/-- The connecting character, written additively in k. -/
noncomputable def θ (d : Data Γ ι z) : Γ →* Multiplicative k where
  toFun g := Multiplicative.ofAdd (d.fixed g).choose
  map_one' := by
    change (d.fixed 1).choose = (0 : k)
    apply d.inj
    simpa using (d.fixed 1).choose_spec
  map_mul' g h := by
    rw [← ofAdd_add]
    change (d.fixed (g*h)).choose = (d.fixed g).choose + (d.fixed h).choose
    apply d.inj
    rw [map_add, (d.fixed (g*h)).choose_spec, (d.fixed g).choose_spec,
      ← d.trivial g (d.fixed h).choose, (d.fixed h).choose_spec, smul_sub, mul_smul]
    abel

theorem difference (g : Γ) : ι (θ d g).toAdd = g • z - z := (d.fixed g).choose_spec

/-- A different lift gives the same character. -/
theorem independent {z' : M} (d' : Data Γ ι z') {a : k} (ha : z' = z + ι a) :
    θ d' = θ d := by
  ext g
  apply d.inj
  rw [difference, difference, ha, smul_add, d.trivial]
  abel

section Tower
variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]

/-- To approximate r at a deeper level we may use an actual square. No
surjectivity of Γ → K is required, and K can be noncommutative. -/
theorem square_witness (π : Γ →* K) (dense : DenseRange π) (r : Γ)
    (square : ∃ s : K, s ^ 2 = π r) (U : OpenSubgroup K) :
    ∃ γ : Γ, π (r * (γ ^ 2)⁻¹) ∈ U := by
  obtain ⟨s, hs⟩ := square
  let f : K → K := fun a => π r * (a ^ 2)⁻¹
  have cf : Continuous f := continuous_const.mul (continuous_pow 2).inv
  have m : s ∈ f ⁻¹' (U : Set K) := by
    change π r * (s ^ 2)⁻¹ ∈ U
    rw [hs, mul_inv_cancel]
    exact U.one_mem
  obtain ⟨γ, hγ⟩ := dense.exists_mem_open (U.isOpen.preimage cf) ⟨s,m⟩
  exact ⟨γ, by rw [map_mul, map_inv, map_pow]; exact hγ⟩

/-- At every deeper level there is an element with the original nonzero value.
In Theorem A, K is the odd closure at the level fixing the chosen vector. -/
theorem survives (two : ∀ a : k, a + a = 0) (π : Γ →* K) (dense : DenseRange π)
    (r : Γ) (square : ∃ s : K, s ^ 2 = π r) (detect : r • z ≠ z) (U : OpenSubgroup K) :
    ∃ g : Γ, π g ∈ U ∧ θ d g = θ d r ∧ θ d g ≠ 1 := by
  obtain ⟨γ, hγ⟩ := square_witness π dense r square U
  have vanish : θ d γ ^ 2 = 1 := by
    rw [pow_two]
    exact congrArg Multiplicative.ofAdd (two (θ d γ).toAdd)
  have eq : θ d (r * (γ ^ 2)⁻¹) = θ d r := by
    rw [map_mul, map_inv, map_pow, vanish, inv_one, mul_one]
  refine ⟨_, hγ, eq, ?_⟩
  rw [eq]
  intro h
  apply detect
  apply sub_eq_zero.mp
  rw [← difference d, h]
  exact map_zero ι

end Tower
end ACSP.Lift

