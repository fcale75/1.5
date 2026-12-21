import ACSP.PicardTrace

/-!
# The unipotent intertwining test in Lemma 4.3

Suppose g has diagonal entries one and intertwines the character
of a principal group defined by a regular diagonal matrix.
For Y = s Eⱼᵢ the two tests gY and Yg are conjugate by g.
Their weighted traces differ by (aᵢ-aⱼ)s gᵢⱼ.
Scale first by the reciprocal of a largest entry of g. Such an
entry must be on the diagonal. Now g is integral, and the same tests
show all off-diagonal entries belong to the level ideal.
-/
namespace ACSP.Picard
open Matrix
open scoped Matrix

variable {P k I : Type*} [Field P] [Field k] {O : Subring P}

theorem largest {T : Type*} [Fintype T] (val : ∀ z : P, z ∈ O ∨ z⁻¹ ∈ O)
    (f : T → P) (e : T) (ne : f e ≠ 0) :
    ∃ i, f i ≠ 0 ∧ ∀ j, (f i)⁻¹ * f j ∈ O := by
  classical
  have step (S : Finset T) : ∃ i, f i ≠ 0 ∧ ∀ j ∈ S, (f i)⁻¹ * f j ∈ O := by
    induction S using Finset.induction_on with
    | empty => exact ⟨e,ne,by simp⟩
    | @insert a S _ ih =>
      obtain ⟨i,ni,h⟩ := ih
      by_cases m : (f i)⁻¹ * f a ∈ O
      · exact ⟨i,ni,fun j hj => (Finset.mem_insert.mp hj).elim (fun h => h.symm ▸ m) (h j)⟩
      have na : f a ≠ 0 := fun z => m (by rw [z,mul_zero]; exact O.zero_mem)
      have r := (val _).resolve_left m
      rw [_root_.mul_inv_rev,inv_inv] at r
      refine ⟨a,na,fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl|mem
      · rw [inv_mul_cancel₀ na]; exact O.one_mem
      have p := O.mul_mem r (h _ mem)
      rwa [mul_assoc,mul_inv_cancel_left₀ ni] at p
  obtain ⟨i,ni,h⟩ := step Finset.univ
  exact ⟨i,ni,fun j => h _ (Finset.mem_univ _)⟩

variable [Fintype I] [DecidableEq I] {ψ : P → kˣ}
    {a : I → P} {b : P} {g : Matrix I I P}

/-- b is the level parameter t^n. A matrix X is the coordinate of
1+bX. This predicate asks for agreement on the intersection. -/
def Intertwines (O : Subring P) (ψ : P → kˣ) (b : P) (a : I → P) (g : Matrix I I P) : Prop :=
  ∀ X Y : Matrix I I P, (∀ i j, X i j ∈ O) → (∀ i j, Y i j ∈ O) → g * X = Y * g →
    ψ (b⁻¹ * trace (diagonal a * X)) = ψ (b⁻¹ * trace (diagonal a * Y))

theorem entry_test (add : ∀ x y, ψ (x+y) = ψ x * ψ y)
    (conductor : ∀ z, (∀ u : O, ψ (z * u.val) = 1) → z ∈ O)
    (regular : ∀ i j, i ≠ j → (a i - a j)⁻¹ ∈ O ∧ a i ≠ a j)
    (inter : Intertwines O ψ b a g)
    {s : P} (bounded : ∀ i j, s * g i j ∈ O) (i j : I) (ne : i ≠ j) :
    b⁻¹ * (s * g i j) ∈ O := by
  obtain ⟨unit,diff⟩ := regular i j ne
  suffices z : (a i - a j) * (b⁻¹ * (s * g i j)) ∈ O by
    have h := O.mul_mem unit z
    rwa [inv_mul_cancel_left₀ (sub_ne_zero.mpr diff)] at h
  apply conductor
  intro u
  let Y := single j i (s*u.val)
  have left (r l : I) : (Y * g) r l ∈ O := by
    by_cases e : r = j
    · subst r
      unfold Y
      rw [single_mul_apply_same,mul_right_comm]
      exact O.mul_mem (bounded _ _) u.property
    · unfold Y
      rw [single_mul_apply_of_ne _ _ _ _ _ e]
      exact O.zero_mem
  have right (r l : I) : (g * Y) r l ∈ O := by
    by_cases e : l = i
    · subst l
      unfold Y
      rw [mul_single_apply_same,← mul_assoc,mul_comm (g r j)]
      exact O.mul_mem (bounded _ _) u.property
    · unfold Y
      rw [mul_single_apply_of_ne _ _ _ _ _ e]
      exact O.zero_mem
  have eq := inter _ _ left right (Matrix.mul_assoc _ _ _).symm
  unfold Y at eq
  rw [trace_mul_comm,Matrix.mul_assoc,trace_single_mul,mul_diagonal,
    ← Matrix.mul_assoc (diagonal a) g,trace_mul_comm (diagonal a * g),
    trace_single_mul,diagonal_mul,smul_eq_mul,smul_eq_mul] at eq
  apply mul_right_cancel (b := ψ (b⁻¹ * (s * u.val * (g i j * a j))))
  rw [one_mul,← add]
  convert eq.symm using 2
  ring

theorem principal [Nonempty I] (val : ∀ z : P, z ∈ O ∨ z⁻¹ ∈ O)
    (add : ∀ x y, ψ (x+y) = ψ x * ψ y)
    (conductor : ∀ z, (∀ u : O, ψ (z * u.val) = 1) → z ∈ O)
    (regular : ∀ i j, i ≠ j → (a i - a j)⁻¹ ∈ O ∧ a i ≠ a j)
    (deep : b⁻¹ ∉ O) (diag : ∀ i, g i i = 1) (inter : Intertwines O ψ b a g) :
    ∀ i j, b⁻¹ * (g - 1) i j ∈ O := by
  obtain ⟨r⟩ := (inferInstance : Nonempty I)
  obtain ⟨⟨i,j⟩,nz,bound⟩ := largest val (fun p : I × I => g p.1 p.2) (r,r)
    (show g r r ≠ 0 by rw [diag]; exact one_ne_zero)
  have e : i = j := by
    by_contra ne
    have z := entry_test add conductor regular inter (s := (g i j)⁻¹)
      (fun a b => bound (a,b)) i j ne
    rw [inv_mul_cancel₀ nz,mul_one] at z
    exact deep z
  subst j
  have int (u v) : 1 * g u v ∈ O := by
    simpa only [diag,inv_one] using bound (u,v)
  intro u v
  by_cases uv : u = v
  · subst v
    simp [diag]
  simpa [one_apply,uv] using entry_test add conductor regular inter int u v uv

end ACSP.Picard
