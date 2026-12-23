import ACSP.HurwitzLargeColumns

/-! # A class with nonzero image for the 64-dimensional extension

The same two values work before and after projection. A nonzero
difference at the origin forces the restriction to reach the top
quotient. If every such submodule is the whole extension, the
restriction gives 128 independent binary characters.
-/
namespace ACSP.Hurwitz.Large
open Words Presentation Machine Module groupCohomology CubicDescent CentralRestriction
noncomputable section

variable {k : Type} [Field k] [CharP k 2] {W : Rep.{0} k H} (b : ℕ → W)

def decode (x : ℕ) : W := ∑ i ∈ Finset.range 256, if x.testBit i then b i else 0

def Columns64 : Prop :=
  ∀ (g : Bool) i, i < 256 →
    W.ρ (if g then B else A) (b i) = decode b (largeColumn g i)

theorem decode_add (x y : ℕ) :
    decode b (x ^^^ y) = decode b x + decode b y := by
  unfold decode
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.testBit_xor]
  have e : b i + b i = 0 := by
    rw [← two_smul k,show (2 : k) = 0 from CharP.cast_eq_zero k 2,zero_smul]
  cases x.testBit i <;> cases y.testBit i <;> simp [e]

omit [CharP k 2] in
theorem low_bits : decode b five.shift = Formula.decode 5 b five.shift := by
  have bits : five.shift < 2^252 := by decide +kernel
  unfold decode Formula.decode
  have eq : count 5 = 252 := rfl
  rw [eq]
  symm
  apply Finset.sum_subset (Finset.range_mono (by decide : 252 ≤ 256))
  intro i hi ne
  have ge : 252 ≤ i := by simpa using ne
  have lt : five.shift < 2^i := lt_of_lt_of_le bits (Nat.pow_le_pow_right (by decide) ge)
  simp [Nat.testBit_lt_two_pow lt]

theorem detected (h : Columns64 b) (e : W →ₗ[k] k)
    (unit : e (b 0) = 1) (away : ∀ i < 252, 4 ≤ i → e (b i) = 0) :
    ∃ z : (stack W).ker, z.val false = 0 ∧ e (z.val true) = 1 := by
  have trim (x : ℕ) : decode b (x &&& (2^256-1)) = decode b x := by
    unfold decode
    apply Finset.sum_congr rfl
    intro i hi
    rw [Nat.testBit_and,Nat.testBit_two_pow_sub_one,decide_eq_true (Finset.mem_range.mp hi),Bool.and_true]
  have form : LargeFormula (W := W) (decode b) := by
    intro g i hi
    have eq : decode b (2^i) = b i := by simp [decode,Nat.testBit_two_pow,hi]
    rw [eq,h g i hi]
  obtain ⟨z,hz,he⟩ := large_lift _ (decode_add b) trim form
  refine ⟨z,hz,?_⟩
  rw [he,low_bits]
  exact Formula.origin 5 b (.inr rfl) e unit away

variable {N : Subgroup H} [N.Normal] [FiniteDimensional k W]
    [FiniteDimensional F (Characters N)]

theorem lower (h : Columns64 b) (e : W →ₗ[k] k)
    (unit : e (b 0) = 1) (away : ∀ i < 252, 4 ≤ i → e (b i) = 0)
    (dim : finrank k W = 64) (triv : ∀ n : N, ∀ v : W, W.ρ n.val v = v)
    (z : H) (central : ∀ g, z*g*z⁻¹*g⁻¹ ∈ N)
    (t : k) (nz : t ≠ 0) (ne : t ≠ 1) (scalar : ∀ v : W, W.ρ z v = t • v)
    (same : ∀ v, e (W.ρ A v) = e (W.ρ B v))
    (full : ∀ U, stable W U → (∃ u ∈ U, e u ≠ 0) → U = ⊤) :
    128 ≤ finrank F (H1 (Rep.trivial F N F)) := by
  obtain ⟨x,hx,he⟩ := detected b h e unit away
  have diff : e (x.val false) ≠ e (x.val true) := by rw [hx,he,map_zero]; exact zero_ne_one
  obtain ⟨f,hf,sp⟩ := witness triv z central t ne scalar e same full x.val
    (LinearMap.mem_ker.mp x.property) diff
  have bound := binary_lower f hf sp z t nz ne scalar
  rw [dim] at bound
  exact bound

end
end ACSP.Hurwitz.Large
