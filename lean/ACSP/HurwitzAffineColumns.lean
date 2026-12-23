import ACSP.HurwitzRowCheck

/-!
# Reading one column of the derivative of a word

Both free generator values are allowed to vary. Evaluation of the
affine word at zero returns its translation part.
-/
namespace ACSP.Hurwitz.Machine
open Words Presentation BinaryMinor

noncomputable section
variable {X : Type} {read : ℕ → X}

theorem model_perm_mul (a b : Model read) : (a*b).perm = a.perm*b.perm := rfl
theorem model_perm_inv (a : Model read) : (a⁻¹).perm = a.perm⁻¹ := rfl
theorem model_perm_pow (a : Model read) (n : ℕ) : (a^n).perm = a.perm^n := rfl
theorem model_code_mul (a b : Model read) : (a*b).code = a.code*b.code := rfl
theorem model_code_inv (a : Model read) : (a⁻¹).code = a.code⁻¹ := rfl
theorem model_code_pow (a : Model read) (n : ℕ) : (a^n).code = a.code^n := rfl

set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

theorem model_at (a b : Model read) (r : Row) (fallback : Pair) :
    read (((relations a.code b.code)[r.val]?.getD fallback).f 0) =
      ((relations a.perm b.perm)[r.val]'(by rw [length]; exact r.isLt)) (read 0) := by
  have h : r.val < (relations a b).length := r.isLt
  have p : (relations a b).map Model.perm = relations a.perm b.perm := by
    simp only [relations,Words.cusp,bracket,List.map_cons,List.map_nil,
      model_perm_mul,model_perm_inv,model_perm_pow]
  have q : (relations a b).map Model.code = relations a.code b.code := by
    simp only [relations,Words.cusp,bracket,List.map_cons,List.map_nil,
      model_code_mul,model_code_inv,model_code_pow]
  have e := congrArg (fun l => l[r.val]?) p
  rw [List.getElem?_map,List.getElem?_eq_getElem h,
    List.getElem?_eq_getElem (by rw [length]; exact r.isLt)] at e
  rw [← q,List.getElem?_map,List.getElem?_eq_getElem h,← Option.some.inj e]
  exact (relations a b)[r.val].forward 0

variable {k : Type} [Field k] [CharP k 2] (V : Rep.{0} k H) (d : Data) (decode : ℕ → V)

theorem run_word (h : Action V d decode) (x : Gen → ℕ) (r : Row) :
    decode (runWord d (x false) (x true) r.val) = stack V (decode ∘ x) r := by
  let a : Model decode := {
    perm := asPerm V (letters V (decode ∘ x) false)
    code := affine d.logWidth d.a d.ai (x false)
    forward := fun i => by
      change decode (act d.logWidth d.a i ^^^ x false) = V.ρ A (decode i) + decode (x false)
      rw [h.add,h.a]
    reverse := fun i => by
      change decode (act d.logWidth d.ai (i ^^^ x false)) = V.ρ A⁻¹ (decode i - decode (x false))
      rw [h.ai,h.add,sub_eq_add_neg,← neg_one_smul k (decode (x false)),CharTwo.neg_eq,one_smul] }
  let b : Model decode := {
    perm := asPerm V (letters V (decode ∘ x) true)
    code := affine d.logWidth d.b d.bi (x true)
    forward := fun i => by
      change decode (act d.logWidth d.b i ^^^ x true) = V.ρ B (decode i) + decode (x true)
      rw [h.add,h.b]
    reverse := fun i => by
      change decode (act d.logWidth d.bi (i ^^^ x true)) = V.ρ B⁻¹ (decode i - decode (x true))
      rw [h.bi,h.add,sub_eq_add_neg,← neg_one_smul k (decode (x true)),CharTwo.neg_eq,one_smul] }
  have e := model_at a b r d.left
  have p : a.perm = asPerm V (letters V (decode ∘ x) false) := rfl
  have q : b.perm = asPerm V (letters V (decode ∘ x) true) := rfl
  rw [p,q,h.zero] at e
  rw [stack_value,← perm_zero]
  have eq := congrArg (fun l => l[r.val]?) (map_relations (asPerm V)
    (letters V (decode ∘ x) false) (letters V (decode ∘ x) true))
  rw [List.getElem?_map,List.getElem?_eq_getElem (by rw [length]; exact r.isLt),
    List.getElem?_eq_getElem (by rw [length]; exact r.isLt)] at eq
  rw [← Option.some.inj eq] at e
  exact e

end
end ACSP.Hurwitz.Machine
