import ACSP.HurwitzColumnProfiles

/-!
# Eight nonunit edge representatives

The first seven columns have the form (1,b,q). The last is
(−i−j−k,0,2). Two more profiles result from a central translation
and one from writing the level-two column with a different scale.
-/
namespace ACSP.Hurwitz.Arithmetic
noncomputable section
open Quaternion

def firstOne (q b : Q) : M := !![1,0,0;b,1,0;q,-star b,1]

def sample : Fin 8 → M := ![
  firstOne (i+j) 0,
  firstOne (i+j+k) 0,
  firstOne (i+j-k) 0,
  firstOne (halves (-1) 3 1 1) 1,
  firstOne (i+i) 0,
  firstOne (-1+i+j+k) (1+i),
  firstOne (-1+i+j-k) (1+i),
  !![-(i+j+k),0,2;0,1,0;2,0,i+j+k]]

set_option maxHeartbeats 3500000
set_option Elab.async false

theorem sample_good : ∀ t, good (sample t) = true := by decide +kernel

def exampleLift (t : Fin 8) : Linear := checked (sample t) (sample_good t)

def examples : Set V := Set.range (fun t => point (exampleLift t))

def sampleIndex : Fin 11 → Fin 8 := ![0,1,2,3,3,4,5,6,0,7,7]

def turn (t : Fin 11) : Linear := if t = 4 ∨ t = 10 then lifts.p else 1

def model (t : Fin 11) : Linear := turn t * exampleLift (sampleIndex t)

def scaleModel (t : Fin 11) : Q :=
  if t = 8 then 2 else star (mat (model t) 0 0)

theorem turn_fix (t : Fin 11) : project (turn t) • point 1 = point 1 := by
  rw [action_point,mul_one,eq_comm,same_point,inv_one,one_mul]
  unfold turn
  split <;> rfl

theorem model_data : ∀ t,
    let s := scaleModel t
    let x := mat (model t)
    let a := (profile t).1
    let b := (profile t).2.1
    x 0 0 * s = ((a:ℚ):Q) ∧ x 2 0 * s = (profile t).2.2 ∧
    test (x 1 0 * s) = true ∧ normSq (x 1 0 * s) = (b:ℚ) ∧
    (a:ℚ)*b = b ∧ (b = 0 ∨ b = 1 ∨ b = 2) := by decide +kernel


end
end ACSP.Hurwitz.Arithmetic
