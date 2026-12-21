import ACSP.SimpleCharacters
import Mathlib.FieldTheory.Perfect
import Mathlib.Tactic.LinearCombination

/-!
# Trace and the coefficient twist

The trace of the square equals the square of the trace in
characteristic two. This follows by additivity from rank one.
The same rank-one expansion computes trace under a semilinear
change of coordinates.
-/
namespace ACSP.SimpleTrace
open Module LinearMap
noncomputable section
variable {k V W : Type} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k V] [FiniteDimensional k W]

omit [FiniteDimensional k V] in
theorem expand (A : End k V) (b : Basis (Fin (finrank k V)) k V) :
    A = ∑ i, (b.coord i).smulRight (A (b i)) := by
  ext x
  conv => lhs; arg -1; rw [← b.sum_repr x]
  simp only [map_sum,map_smul,LinearMap.sum_apply,smulRight_apply,Basis.coord_apply]

theorem semilinear {α β : k →+* k} [RingHomInvPair α β] [RingHomInvPair β α]
    (e : V ≃ₛₗ[α] W) (A : End k V) (B : End k W)
    (eq : ∀ x, e (A x) = B (e x)) :
    trace k W B = α (trace k V A) := by
  let b := finBasis k V
  let f : Fin (finrank k V) → Dual k W := fun i => {
    toFun y := α (b.coord i (e.symm y))
    map_add' := by intro x y; simp
    map_smul' := by
      intro r x
      rw [e.symm.map_smulₛₗ,map_smul,smul_eq_mul,map_mul]
      rw [RingHomInvPair.comp_apply_eq₂]
      rfl }
  have expB : B = ∑ i, (f i).smulRight (e (A (b i))) := by
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := e.surjective y
    rw [← eq]
    conv => lhs; arg -1; arg -1; rw [← b.sum_repr x]
    simp only [map_sum,map_smul,e.map_smulₛₗ,LinearMap.sum_apply,smulRight_apply,f,
      coe_mk,AddHom.coe_mk,e.symm_apply_apply,Basis.coord_apply]
  rw [expB]
  conv => rhs; arg -1; arg -1; rw [expand A b]
  simp only [map_sum,trace_smulRight,f,coe_mk,AddHom.coe_mk,e.symm_apply_apply]

variable [CharP k 2]

theorem square (A : End k V) : trace k V (A^2) = (trace k V A)^2 := by
  have rankone (φ : Dual k V) (v : V) :
      trace k V ((φ.smulRight v)^2) = (trace k V (φ.smulRight v))^2 := by
    have e : (φ.smulRight v)^2 = φ v • φ.smulRight v := by
      ext x
      simp only [sq,End.mul_apply,smulRight_apply,map_smul,LinearMap.smul_apply]
      rw [smul_comm]
    rw [e,map_smul,trace_smulRight,smul_eq_mul,sq]
  have step (A B : End k V) (ha : trace k V (A^2) = (trace k V A)^2)
      (hb : trace k V (B^2) = (trace k V B)^2) :
      trace k V ((A+B)^2) = (trace k V (A+B))^2 := by
    have zero : (2:k) = 0 := by simpa using CharP.cast_eq_zero k 2
    rw [map_add,add_pow_char,← ha,← hb]
    simp only [sq,mul_add,add_mul,map_add,trace_mul_comm k B A]
    linear_combination trace k V (A*B) * zero
  let b := finBasis k V
  rw [expand A b]
  exact Finset.sum_induction _ (fun x => trace k V (x^2) = (trace k V x)^2) step
    (by simp) (fun _ _ => rankone _ _)

theorem power (A : End k V) (f : ℕ) :
    trace k V (A ^ (2^f : ℕ)) = (trace k V A) ^ (2^f : ℕ) := by
  induction f with
  | zero => simp
  | succ f ih => rw [pow_succ,pow_mul,pow_mul,square,ih]

end
end ACSP.SimpleTrace
