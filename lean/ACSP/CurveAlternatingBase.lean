import ACSP.CurveAlternating

/-! # Extending the alternating form of one curve to the local field -/
namespace ACSP.Arithmetic.HamiltonSplit
open Matrix Module
open scoped Classical
noncomputable section
variable {K : Type} [Field K] {O : Subring K}
local notation "V" => Fin 2 → K


namespace PlaneForm

def determinant (u : Oˣ) : PlaneForm O where
  form := LinearMap.mk₂ K
    (fun (x y : Fin 2 → K) => u.val.val * (x 0*y 1-x 1*y 0))
    (by intros; simp only [Pi.add_apply]; ring)
    (by intros; simp only [Pi.smul_apply,smul_eq_mul]; ring)
    (by intros; simp only [Pi.add_apply]; ring)
    (by intros; simp only [Pi.smul_apply,smul_eq_mul]; ring)
  alt x := by simp [mul_comm (x 0) (x 1)]
  perfect x := by
    change (∀ y : Fin 2 → K, IntegralRow O y →
      u.val.val * (x 0 * y 1 - x 1 * y 0) ∈ O) ↔ _
    constructor
    · intro h
      have test (y : Fin 2 → K) (hy : IntegralRow O y) : x 0 * y 1 - x 1 * y 0 ∈ O := by
        have mem := O.mul_mem u.inv.property (h y hy)
        rw [← mul_assoc,show u.inv.val * u.val.val = 1 from congrArg Subtype.val u.inv_val,one_mul] at mem
        exact mem
      intro i
      fin_cases i
      · simpa using test ![0,1] (by intro j; fin_cases j <;> simp)
      · simpa using O.neg_mem (test ![1,0] (by intro j; fin_cases j <;> simp))
    · exact fun hx y hy => O.mul_mem u.val.property
        (O.sub_mem (O.mul_mem (hx 0) (hy 1)) (O.mul_mem (hx 1) (hy 0)))

variable {L : Type} [Field L] {R : Subring L}
    (A : PlaneForm O) (out : ∃ x : K, x ∉ O) (f : K →+* L)
    (integral : ∀ x ∈ O, f x ∈ R)

def extend (A : PlaneForm O) (out : ∃ x : K, x ∉ O) (f : K →+* L)
    (integral : ∀ x ∈ O, f x ∈ R) : PlaneForm R :=
  determinant (Units.map (f.restrict O R integral).toMonoidHom
    (A.factor out).choose)

theorem extend_eq (x y : Fin 2 → K) :
    (A.extend out f integral).form (f ∘ x) (f ∘ y) = f (A.form x y) := by
  rw [(A.factor out).choose_spec,map_mul,map_sub,map_mul,map_mul]
  rfl

end PlaneForm


end
end ACSP.Arithmetic.HamiltonSplit

