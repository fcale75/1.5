import ACSP.AlbertOrbit

/-! # The entries in a column of a trace-one idempotent -/
namespace ACSP.Cayley.Double
open Matrix Module
noncomputable section
variable {F O : Type} [Field F] [NonAssocRing O] [Module F O] [StarRing O]
    [IsScalarTower F O O] [SMulCommClass F O O]
    (M : Composition F O) {h : Fin 3 → Fˣ}

omit [StarRing O] [IsScalarTower F O O] [SMulCommClass F O O] in
theorem three_vanish (f : Fin 3 → O) (s : ∑ i, f i = 0)
    (i j : Fin 3) (ne : i ≠ j) (hi : f i = 0) (hj : f j = 0) (k : Fin 3) : f k = 0 := by
  by_cases e : k = i
  · exact e.symm ▸ hi
  by_cases e' : k = j
  · exact e'.symm ▸ hj
  rw [Finset.sum_eq_single k] at s
  · exact s
  · intro l _ n
    rcases (show l = i ∨ l = j by omega) with rfl|rfl <;> assumption
  simp

include M in
theorem star_order (x : O) : star x * x = x * star x := by
  have e : star x = (2 * M.re x) • (1 : O) - x := eq_sub_of_add_eq' (M.trace x)
  rw [e,sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,one_mul,mul_one]

include M in
theorem opposite_product {p : Mat O} (herm : SelfAdjoint h p) (i j : Fin 3) :
    p i j * p j i = p j i * p i j := by
  apply smul_right_injective O (h j).ne_zero
  dsimp only
  rw [← mul_smul_comm,← smul_mul_assoc,herm j i,mul_smul_comm,smul_mul_assoc,star_order M]

variable [CharZero F]

omit [StarRing O] [IsScalarTower F O O] [SMulCommClass F O O] in
include F in
theorem symmetric_zero (q : Fin 3 → Fin 3 → O) (sym : ∀ i j, q i j = q j i)
    (diag : ∀ i, q i i = 0) (zero : ∀ i, ∑ j, q i j = 0) (i j : Fin 3) :
    q i j = 0 := by
  have a := zero 0
  have b := zero 1
  have c := zero 2
  simp only [Fin.sum_univ_three,diag,sym 1 0,sym 2 0,sym 2 1,zero_add,add_zero] at a b c
  have z : q 0 1 = 0 := by
    apply smul_right_injective O (two_ne_zero : (2 : F) ≠ 0)
    dsimp only
    rw [smul_zero,two_smul F,show q 0 1 + q 0 1 =
      (q 0 1 + q 0 2) + (q 0 1 + q 1 2) - (q 0 2 + q 1 2) by abel,a,b,c,add_zero,sub_zero]
  rw [z,zero_add] at a b
  fin_cases i <;> fin_cases j <;> simp [diag,sym 1 0,sym 2 0,sym 2 1,z,a,b]

include M in
theorem column_product {p : Mat O} {d : Fin 3 → F} (herm : SelfAdjoint h p)
    (sq : p * p = p) (diag : ∀ i, p i i = d i • (1 : O))
    (tr : d 0 + d 1 + d 2 = 1) (i j k : Fin 3) :
    p j i * p i k = d i • p j k := by
  let q := fun j k i => p j i * p i k - d i • p j k
  have zero (j k) : ∑ i, q j k i = 0 := by
    unfold q
    rw [Finset.sum_sub_distrib,← Matrix.mul_apply,sq,← Finset.sum_smul,
      Fin.sum_univ_three,tr,one_smul,sub_self]
  have left (j k) : q j k j = 0 := by
    unfold q
    rw [diag j,smul_mul_assoc,one_mul,sub_self]
  have right (j k) : q j k k = 0 := by
    unfold q
    rw [diag k,mul_smul_comm,mul_one,sub_self]
  apply sub_eq_zero.mp
  by_cases ne : j = k
  · subst k
    refine symmetric_zero (F := F) (fun l r => q l l r) ?_ (fun l => left l l) (fun l => zero l l) j i
    intro l r
    unfold q
    rw [opposite_product M herm l r,diag l,diag r,smul_comm]
  exact three_vanish _ (zero j k) j k ne (left j k) (right j k) i

end
end ACSP.Cayley.Double
