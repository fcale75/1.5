import ACSP.BinaryShear

/-!
# Conjugating the last symplectic pair

For r nonzero, apply the crossing shear and then multiply the
first Lagrangian by 1/r and the second by r. A matrix 1 + s r² X
on the last pair then acts by a polynomial in r. At r = 0 this
polynomial gives the binary shear.
-/
namespace ACSP.Sp.Line
open Matrix Shear Hermitian.QuaternionModel
open scoped Matrix
noncomputable section
variable {P : Type*} [Field P]

def movePair (r : Pˣ) : GroupSp (Fin 3) P :=
  levi (gramMatrix (fun _ => r⁻¹)) * upper (crossing P) crossing_sym

theorem move_left (r : Pˣ) (x : Vec (Fin 3) P) (i : Fin 3) :
    act (movePair r) x (.inl i) = (r.val)⁻¹ *
      (x (.inl i) + ![0,x (.inr 2),x (.inr 1)] i) := by
  obtain ⟨a,b,rfl⟩ := split x
  rw [movePair,act_mul,torus_left,upper_act]
  fin_cases i <;> simp [crossing,dotProduct,Fin.sum_univ_three] <;> rfl

theorem move_right (r : Pˣ) (x : Vec (Fin 3) P) (i : Fin 3) :
    act (movePair r) x (.inr i) = r.val * x (.inr i) := by
  obtain ⟨a,b,rfl⟩ := split x
  rw [movePair,act_mul,torus_right,upper_act]
  rfl

def polynomial (s r : P) (X : Binary P) (x : Vec (Fin 3) P) : Vec (Fin 3) P :=
  let q := s * r^2
  let u := r^2 * x (.inl 2) - x (.inr 1)
  let v := x (.inr 2)
  let y := X 1 0 * u + (-X 0 0 - q * X.det) * v
  Sum.elim ![x (.inl 0), x (.inl 1) + s * y,
    x (.inl 2) + s * (X 0 0 * u + X 0 1 * v)]
    ![x (.inr 0), x (.inr 1), x (.inr 2) + q * y]

theorem at_zero (s : P) (X : Binary P) (x : Vec (Fin 3) P) :
    polynomial s 0 X x = act (upper (binaryBlock s X) (binary_sym s X)) x := by
  obtain ⟨a,b,rfl⟩ := split x
  rw [upper_act]
  funext k
  rcases k with i|i <;> fin_cases i <;>
    simp [polynomial,binaryBlock,vecHead,vecTail,dotProduct,Fin.sum_univ_three] <;> ring

variable {ι : SL P →* GroupSp (Fin 3) P} (axis : ActsOnPair 2 ι)
include axis

theorem pair_action_left (g : SL P) (x : Vec (Fin 3) P) (i : Fin 3) :
    act (ι g) x (.inl i) = if i = 2 then
      g.val 0 0 * x (.inl 2) + g.val 0 1 * x (.inr 2) else x (.inl i) := by
  have h := congrFun (axis g x i) 0
  by_cases e : i = 2 <;> simpa [e,pairAt,mulVec,dotProduct,Fin.sum_univ_two] using h

theorem pair_action_right (g : SL P) (x : Vec (Fin 3) P) (i : Fin 3) :
    act (ι g) x (.inr i) = if i = 2 then
      g.val 1 0 * x (.inl 2) + g.val 1 1 * x (.inr 2) else x (.inr i) := by
  have h := congrFun (axis g x i) 1
  by_cases e : i = 2 <;> simpa [e,pairAt,mulVec,dotProduct,Fin.sum_univ_two] using h

set_option maxHeartbeats 600000 in
theorem polynomial_move {s : P} (ns : s ≠ 0) (r : Pˣ) {g : SL P} {X : Binary P}
    (h : g.val = 1 + (s * r.val^2) • X) (x : Vec (Fin 3) P) :
    polynomial s r.val X (act (movePair r) x) = act (movePair r) (act (ι g) x) := by
  have tr := trace_correction (mul_ne_zero ns (pow_ne_zero 2 r.ne_zero)) h
  funext k
  rcases k with i|i <;> fin_cases i <;>
    simp [polynomial,move_left,move_right,pair_action_left axis,pair_action_right axis,
      h,tr] <;> field_simp <;> ring

theorem conjugate {s : P} (ns : s ≠ 0) (r : Pˣ) {g : SL P} {X : Binary P}
    (h : g.val = 1 + (s * r.val^2) • X) (x : Vec (Fin 3) P) :
    act (movePair r * ι g * (movePair r)⁻¹) x = polynomial s r.val X x := by
  have e := polynomial_move axis ns r h (act (movePair r)⁻¹ x)
  rw [← act_mul,mul_inv_cancel,act_one] at e
  rw [act_mul,act_mul,e]

end
end ACSP.Sp.Line
