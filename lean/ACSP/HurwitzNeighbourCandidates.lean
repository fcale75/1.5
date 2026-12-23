import ACSP.HurwitzIntegerArithmetic

/-!
# A complete test for possible unit neighbours

Once the middle entry and η are known, multiplication by c recovers
n times the top entry. Reject nonintegral quotients and failures
of isotropy before looking up the pair in the proposed list.
-/
namespace ACSP.Hurwitz.Arithmetic
noncomputable section
open Quaternion

namespace Tuple

abbrev Column := Tuple × Tuple × Tuple
abbrev Node := Tuple × Tuple

def row : Fin 8 → Column := ![
  ((1,0,0,0),(0,0,0,0),(0,1,1,0)),
  ((1,0,0,0),(0,0,0,0),(-1,0,0,2)),
  ((1,0,0,0),(0,0,0,0),(1,2,2,-2)),
  ((1,0,0,0),(1,0,0,0),(-1,1,0,1)),
  ((1,0,0,0),(0,0,0,0),(0,2,0,0)),
  ((1,0,0,0),(1,1,0,0),(-2,0,0,2)),
  ((1,0,0,0),(1,1,0,0),(0,2,2,-2)),
  ((1,0,0,-2),(0,0,0,0),(2,0,0,0))]

def unsigned : Fin 12 → Tuple := ![(1,0,0,0),(0,1,0,0),(0,0,1,0),(-1,-1,-1,2),(0,0,0,1),(-1,0,-1,1),(0,1,1,-1),(-1,-1,0,1),(1,0,0,-1),(1,1,1,-1),(0,-1,0,1),(0,0,-1,1)]

def unit (t : Bool × Fin 12) : Tuple :=
  if t.1 then scale (unsigned t.2) (-1) else unsigned t.2

def mid : MiddleIndex → Tuple
  | none => (0,0,0,0)
  | some (false,t) => unit t
  | some (true,t) => prod (unit t) (1,1,0,0)

def topNumerator (p : Column) (y η : Tuple) : Tuple :=
  prod p.2.2 (sub (sub η (prod (conj p.2.1) y)) (conj p.1))

def candidate (p : Column) (data : List Node) (i : MiddleIndex) (j : Bool × Fin 12) : Bool :=
  let y := mid i
  let x := topNumerator p y (unit j)
  let n := norm p.2.2
  if tr x + n * norm y = 0 then
    let a := divide x n
    if scale a n = x then decide ((a,y) ∈ data) else true
  else true

abbrev Complete (p : Column) (data : List Node) :=
  ∀ i j, candidate p data i j = true

theorem row_val : ∀ t, val (row t).1 = mat (exampleLift t) 0 0 ∧
    val (row t).2.1 = mat (exampleLift t) 1 0 ∧ val (row t).2.2 = mat (exampleLift t) 2 0 :=
  by decide +kernel

theorem unit_val : ∀ t, val (unit t) = signed t := by decide +kernel

theorem mid_val : ∀ t, val (mid t) = middle t := by decide +kernel

theorem row_nonzero : ∀ t, norm (row t).2.2 ≠ 0 := by decide +kernel

theorem numerator_eq (p : Column) (x y η : Tuple)
    (e : val η = inner (val p.1) (val p.2.1) (val p.2.2) (val x) (val y) 1) :
    topNumerator p y η = scale x (norm p.2.2) := by
  apply injective
  rw [topNumerator,value_prod,value_sub,value_sub,value_prod,value_conj,value_conj,
    value_scale,value_norm,e]
  simpa only [mul_one] using solve_top (val p.1) (val p.2.1) (val p.2.2) (val x) (val y) 1

theorem lookup {p : Column} {data : List Node} (h : Complete p data)
    (hn : norm p.2.2 ≠ 0) (x : Tuple) (i : MiddleIndex) (j : Bool × Fin 12)
    (iso : (val x).re = -normSq (val (mid i)) / 2)
    (e : val (unit j) = inner (val p.1) (val p.2.1) (val p.2.2) (val x) (val (mid i)) 1) :
    (x,mid i) ∈ data := by
  have k := h i j
  have z : tr x + norm (mid i) = 0 := by
    have r : (tr x:ℚ) + norm (mid i) = 0 := by rw [value_tr,value_norm]; linarith
    exact_mod_cast r
  have eq : tr (scale x (norm p.2.2)) + norm p.2.2 * norm (mid i) = 0 := by
    rw [show tr (scale x (norm p.2.2)) = norm p.2.2 * tr x by simp [scale,tr]; ring,
      ← mul_add,z,mul_zero]
  simpa only [candidate,numerator_eq _ _ _ _ e,eq,divide_scale _ hn,ite_true,
    decide_eq_true_eq] using k

end Tuple


end
end ACSP.Hurwitz.Arithmetic
