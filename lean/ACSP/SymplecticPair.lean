import ACSP.AxisInclusion

/-!
# Separating the last symplectic pair

In the order with all first coordinates together, omitting one pair
removes the last coordinate from each half of the vector.
-/
namespace ACSP.Sp
open Matrix
open scoped Matrix
noncomputable section
variable {n : ℕ} {P : Type*}

def prefixVec (x : Vec (Fin (n+1)) P) : Vec (Fin n) P :=
  Sum.elim (fun i => x (.inl i.castSucc)) (fun i => x (.inr i.castSucc))

def appendPair (x : Vec (Fin n) P) (z : Fin 2 → P) : Vec (Fin (n+1)) P :=
  Sum.elim (Fin.snoc (α := fun _ => P) (x ∘ Sum.inl) (z 0))
    (Fin.snoc (α := fun _ => P) (x ∘ Sum.inr) (z 1))

theorem prefix_append (x : Vec (Fin n) P) (z : Fin 2 → P) :
    prefixVec (appendPair x z) = x := by
  funext i
  cases i <;> simp [prefixVec,appendPair]

theorem pair_append (x : Vec (Fin n) P) (z : Fin 2 → P) :
    pairAt (Fin.last n) (appendPair x z) = z := by
  funext i
  fin_cases i <;> simp [pairAt,appendPair]

theorem append_prefix (x : Vec (Fin (n+1)) P) :
    appendPair (prefixVec x) (pairAt (Fin.last n) x) = x := by
  funext i
  rcases i with i|i <;> cases i using Fin.lastCases <;> simp [prefixVec,pairAt,appendPair]

def separate (n : ℕ) (P : Type*) [Field P] :
    Vec (Fin (n+1)) P ≃ₗ[P] Vec (Fin n) P × (Fin 2 → P) where
  toFun x := (prefixVec x,pairAt (Fin.last n) x)
  invFun z := appendPair z.1 z.2
  left_inv := append_prefix
  right_inv z := Prod.ext (prefix_append _ _) (pair_append _ _)
  map_add' x y := by
    apply Prod.ext
    · funext i; cases i <;> rfl
    funext i; fin_cases i <;> rfl
  map_smul' c x := by
    apply Prod.ext
    · funext i; cases i <;> rfl
    funext i; fin_cases i <;> rfl

variable [Field P]

theorem pair_formula {I : Type*} [DecidableEq I] [Fintype I] (x y : Vec I P) :
    form x y = -(∑ i, x (.inl i) * y (.inr i)) + ∑ i, x (.inr i) * y (.inl i) := by
  have e (v : Vec I P) : v = Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) := by
    funext i; cases i <;> rfl
  conv_lhs => rw [e x,e y,form_pair]
  rfl

theorem form_prefix (x y : Vec (Fin (n+1)) P) :
    form x y = form (prefixVec x) (prefixVec y) -
      pairAt (Fin.last n) x 0 * pairAt (Fin.last n) y 1 +
      pairAt (Fin.last n) x 1 * pairAt (Fin.last n) y 0 := by
  rw [pair_formula,Fin.sum_univ_castSucc,Fin.sum_univ_castSucc
    (fun i => x (.inr i) * y (.inl i)),pair_formula]
  simp [prefixVec,pairAt]
  ring

end
end ACSP.Sp
