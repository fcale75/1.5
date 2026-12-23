import ACSP.HurwitzPrimitiveColumn
import ACSP.HurwitzConeBound

/-!
# Testing triangles with ordered side levels

Group the possible inner products η by −Tr(c η t̄). The middle
entry y determines this integer, so each y only needs its own list.
The numerator fixes the top entry uniquely. Test for integrality
and a common right divisor before searching the known unit graph.
-/
namespace ACSP.Hurwitz.Arithmetic
noncomputable section
open Quaternion

namespace Tuple

def etaKey (p : Column) (t η : Tuple) :=
  -tr (prod (prod p.2.2 η) (conj t))

def midKey (p : Column) (t y : Tuple) :=
  norm p.2.2 * norm y + norm p.2.1 * norm t -
    tr (prod (prod p.2.2 (prod (conj p.2.1) y)) (conj t))

def numerator (p : Column) (t y η : Tuple) :=
  prod p.2.2 (sub (sub η (prod (conj p.2.1) y)) (prod (conj p.1) t))

def eligible (t η : Tuple) : Bool := decide (0 < norm η ∧ norm η ≤ norm t)

def buckets (p : Column) (t : Tuple) : List (List Tuple) :=
  let possible := smallBall.filter (eligible t)
  (List.range 33).map (fun i : ℕ => possible.filter (fun η => decide (etaKey p t η = (i:ℤ)-16)))

def bucket (bs : List (List Tuple)) (k : ℤ) : List Tuple :=
  bs[(k+16).toNat]?.getD []

def coversKeys (p : Column) (t : Tuple) (bs : List (List Tuple)) : Bool :=
  smallBall.all (fun η => if eligible t η then decide (η ∈ bucket bs (etaKey p t η)) else true)

def inspect (i : Fin 8) (l : Fin 6) (y η : Tuple) : Bool :=
  let n := norm (row i).2.2
  let w := numerator (row i) (bottom l) y η
  let x := divide w n
  if scale x n = w then
    (rightDivides (divisor l) y && rightDivides (divisor l) x) ||
      (nodes i).any (fun u => decide (norm (edge (x,y,bottom l) u) = 1))
  else true

def scan (i : Fin 8) (l : Fin 6) (bs : List (List Tuple)) : Bool :=
  largeBall.all (fun y =>
    (bucket bs (midKey (row i) (bottom l) y)).all (inspect i l y))

def search (i : Fin 8) (l : Fin 6) : Bool :=
  let p := row i
  let t := bottom l
  let bs := buckets p t
  if norm t ≤ norm p.2.2 then coversKeys p t bs && scan i l bs else true

theorem keys_equal {p : Column} {x y t η : Tuple}
    (h : val η = inner (val p.1) (val p.2.1) (val p.2.2) (val x) (val y) (val t))
    (a : (val p.1 * star (val p.2.2)).re = -normSq (val p.2.1) / 2)
    (b : (val x * star (val t)).re = -normSq (val y) / 2) :
    etaKey p t η = midKey p t y := by
  have e : (etaKey p t η:ℚ) = midKey p t y := by
    simp only [etaKey,midKey,Int.cast_neg,Int.cast_add,Int.cast_sub,Int.cast_mul,
      value_tr,value_norm,value_prod,value_conj,h]
    linarith only [inner_real a b]
  exact_mod_cast e

theorem numerator_value {p : Column} {x y t η : Tuple}
    (h : val η = inner (val p.1) (val p.2.1) (val p.2.2) (val x) (val y) (val t)) :
    numerator p t y η = scale x (norm p.2.2) := by
  apply injective
  simp only [numerator,value_prod,value_conj,value_sub,value_scale,value_norm,h]
  exact solve_top _ _ _ _ _ _

end Tuple


end
end ACSP.Hurwitz.Arithmetic
