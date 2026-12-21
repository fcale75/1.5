import ACSP.LineConjugation

/-!
# Uniformity on compact sets of two by two matrices

The quotient by the limiting shear is one at r = 0. Its matrix
entries extend continuously even for parameters X that do not
give determinant one. Compactness makes the bound on r uniform.
-/
namespace ACSP.Sp.Line
open Matrix Filter Topology Shear
open scoped Matrix
noncomputable section

variable {P : Type*} [Field P]

abbrev Large (P : Type*) := Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) P

def polynomialMatrix (s r : P) (X : Binary P) : Large P :=
  Matrix.of fun i j => polynomial s r X (basis P j) i

def limitShear (s : P) (X : Binary P) := upper (binaryBlock s X) (binary_sym s X)

def remainder (s r : P) (X : Binary P) : Large P :=
  ((limitShear s X)⁻¹).val * polynomialMatrix s r X

theorem zero_remainder (s : P) (X : Binary P) : remainder s 0 X = 1 := by
  have e : polynomialMatrix s 0 X = (limitShear s X).val := by
    ext i j
    simp only [polynomialMatrix,of_apply,at_zero,act,basis,mulVec_single_one]
    rfl
  rw [remainder,e]
  exact congrArg Subtype.val (inv_mul_cancel (limitShear s X))

theorem remainder_eq {ι : SL P →* GroupSp (Fin 3) P} (axis : ActsOnPair 2 ι)
    {s : P} (ns : s ≠ 0) (r : Pˣ) {g : SL P} {X : Binary P}
    (h : g.val = 1 + (s * r.val^2) • X) :
    remainder s r.val X = ((limitShear s X)⁻¹ * (movePair r * ι g * (movePair r)⁻¹)).val := by
  have e : polynomialMatrix s r.val X = (movePair r * ι g * (movePair r)⁻¹).val := by
    ext i j
    simp only [polynomialMatrix,of_apply,← conjugate axis ns r h,act,basis,mulVec_single_one]
    rfl
  rw [remainder,e]
  rfl

variable [TopologicalSpace P] [IsTopologicalRing P]

theorem continuous_binary (s : P) : Continuous (binaryBlock s) := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [binaryBlock] <;> fun_prop

theorem continuous_polynomial (s : P) :
    Continuous (fun x : P × Binary P => polynomialMatrix s x.1 x.2) := by
  apply continuous_matrix
  intro i j
  rcases i with i|i <;> fin_cases i <;>
    simp [polynomialMatrix,polynomial,Matrix.det_fin_two] <;> fun_prop

theorem continuous_remainder (s : P) :
    Continuous (fun x : P × Binary P => remainder s x.1 x.2) := by
  have e (X : Binary P) : (limitShear s X)⁻¹ = upper (-binaryBlock s X) (binary_sym s X).neg := by
    apply inv_eq_of_mul_eq_one_right
    rw [limitShear,← upper_add]
    exact Subtype.ext (by
      change fromBlocks 1 (binaryBlock s X + -binaryBlock s X) 0 1 = 1
      rw [add_neg_cancel,fromBlocks_one])
  simp only [remainder,e]
  exact (continuous_const.matrix_fromBlocks ((continuous_binary s).comp continuous_snd).neg
    continuous_const continuous_const).matrix_mul (continuous_polynomial s)

omit [IsTopologicalRing P] in
theorem compact_limit {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : P × X → Y) (ct : Continuous f) {y : Y} (e : ∀ x, f (0,x) = y)
    {r : ℕ → P} (lim : Tendsto r atTop (𝓝 0))
    {K : Set X} (cp : IsCompact K) {O : Set Y} (near : O ∈ 𝓝 y) :
    ∀ᶠ n in atTop, ∀ x ∈ K, f (r n,x) ∈ O := by
  have contain : ({0} : Set P) ×ˢ K ⊆ f ⁻¹' interior O := by
    rintro ⟨a,x⟩ ⟨(rfl : a = 0),_⟩
    change f (0,x) ∈ interior O
    rw [e]
    exact mem_interior_iff_mem_nhds.mpr near
  obtain ⟨A,B,ha,_,zero,subK,inc⟩ := generalized_tube_lemma isCompact_singleton cp
    (isOpen_interior.preimage ct) contain
  filter_upwards [lim.eventually (ha.eventually_mem (zero (Set.mem_singleton 0)))] with n hn x hx
  apply interior_subset
  exact inc (show (r n,x) ∈ A ×ˢ B from ⟨hn,subK hx⟩)

theorem uniform_move {ι : SL P →* GroupSp (Fin 3) P} (axis : ActsOnPair 2 ι)
    {s : P} (ns : s ≠ 0) {r : ℕ → Pˣ} (lim : Tendsto (fun n => (r n).val) atTop (𝓝 0))
    {K : Set (Binary P)} (cp : IsCompact K) {U : Set (GroupSp (Fin 3) P)}
    (near : U ∈ 𝓝 1) :
    ∀ᶠ n in atTop, ∀ X ∈ K, ∀ g : SL P, g.val = 1 + (s * (r n).val^2) • X →
      (limitShear s X)⁻¹ * (movePair (r n) * ι g * (movePair (r n))⁻¹) ∈ U := by
  rw [nhds_subtype,mem_comap] at near
  obtain ⟨O,hO,sub⟩ := near
  filter_upwards [compact_limit _ (continuous_remainder s) (zero_remainder s) lim cp (O := O) hO] with n hn X hX g hg
  apply sub
  have he : remainder s (r n).val X ∈ O := hn X hX
  rw [remainder_eq axis ns (r n) hg] at he
  exact he

end
end ACSP.Sp.Line
