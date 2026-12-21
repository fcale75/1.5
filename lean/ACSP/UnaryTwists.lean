import ACSP.UnaryBall

/-!
# The two twists of the one-variable representation

Conjugation by diag(d,1) sends n(r) to n(dr). Thus the two
nonzero upper unipotent frequencies lie in disjoint square
classes whenever d is a nonsquare.
-/
namespace ACSP.Sp.Line
open Matrix
open scoped Matrix
noncomputable section
variable {P : Type*} [Field P]

def change (d : Pˣ) (g : SL P) : SL P :=
  ⟨!![g.val 0 0,d.val*g.val 0 1; d.inv*g.val 1 0,g.val 1 1],by
    have e := g.property
    rw [det_fin_two] at e
    simp only [det_fin_two,of_apply,cons_val_zero,cons_val_one]
    rw [mul_mul_mul_comm d.val,d.val_inv,one_mul]
    exact e⟩

theorem undo (d : Pˣ) (g : SL P) : change d⁻¹ (change d g) = g := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [change]

def twist (d : Pˣ) : SL P ≃* SL P where
  toFun := change d
  invFun := change d⁻¹
  left_inv := undo d
  right_inv g := by simpa using undo d⁻¹ g
  map_mul' g h := by
    apply Subtype.ext
    change (change d (g*h)).val = (change d g).val * (change d h).val
    have e : (g*h).val = g.val * h.val := rfl
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [change,e,Matrix.mul_apply,Fin.sum_univ_two,mul_mul_mul_comm]
    all_goals ring

theorem twist_n (d : Pˣ) (r : P) : twist d (n r) = n (d.val*r) := by
  apply Subtype.ext
  change (change d (n r)).val = _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [change,n]

def representative (d : Pˣ) : Bool → Pˣ := fun s => if s then d else 1
def signs (d : Pˣ) : Bool → SL P ≃* SL P := fun s => twist (representative d s)

end
end ACSP.Sp.Line

namespace ACSP.Sp.ThreeVariables
open Matrix Hermitian.QuaternionModel Shear Slices Weil Axis
open scoped Matrix
noncomputable section
variable {P k : Type*} [Field P] [Field k] [TopologicalSpace P] [IsTopologicalRing P]
    [NeZero (2:P)] [LocallyCompactSpace P] [T2Space P] [TotallyDisconnectedSpace P]
    {ψ : P → kˣ} {c : P} (M : ThreeVariables ψ c)
    (D : CharacterData ψ) (nc : c ≠ 0)
    {a : Line.SL P →* GroupSp (Fin 3) P} (ha : ActsOnPair 2 a)
open ClassSet

def marked (D : CharacterData ψ) (nc : c ≠ 0) (ha : ActsOnPair 2 a)
    (d : Pˣ) (ns : ¬IsSquare d.val) :
    Marks.Pair P (twists (M.unary D nc ha) (Line.signs d)) where
  val := (space k P false).subtype
  faithful := Subtype.val_injective
  compact y := y.property.2.1
  ψ := { toFun x := ψ x.toAdd
         map_one' := by
           change ψ 0 = 1
           exact mul_left_cancel (show ψ 0 * ψ 0 = ψ 0 * 1 by rw [← D.add,add_zero,mul_one])
         map_mul' x y := D.add _ _ }
  nontrivial := D.nt
  c i := (Line.representative d i).val*c
  disjoint x y _ ny := by
    change (1:P)*c*x^2 ≠ d.val*c*y^2
    intro e
    rw [one_mul,mul_comm d.val,mul_assoc c d.val] at e
    have h := mul_left_cancel₀ nc e
    exact ns ⟨x/y,by rw [← pow_two,div_pow,h,mul_div_cancel_right₀ _ (pow_ne_zero 2 ny)]⟩
  n := Line.n
  noncentral := Line.n_noncentral
  lc r i := (D.lc.comp_continuous
    (show Continuous (fun x : P => r * ((Line.representative d i).val*c*x^2)) by fun_prop)).comp Units.val
  act i r y x := by
    change (M.unary D nc ha (Line.twist (Line.representative d i) (Line.n r)) y).val x =
      (ψ (r * ((Line.representative d i).val*c*x^2)) : k) * y.val x
    rw [Line.twist_n,unary_upper,mul_comm _ r,mul_assoc r,← mul_assoc (Line.representative d i).val]

end
end ACSP.Sp.ThreeVariables
