import ACSP.HurwitzGraphTheorem

/-!
# Enumerating small Hurwitz integers

The last coefficient d is twice the last quaternion coordinate.
With d fixed, the remaining doubled coordinates all have parity d.
-/
namespace ACSP.Hurwitz.Arithmetic
noncomputable section
open Quaternion

namespace Tuple

def interval (m : ℕ) : List ℤ :=
  (List.range (2*m+1)).map (fun t : ℕ => (t:ℤ) - m)

def coordinates (m : ℕ) (d : ℤ) : List ℤ :=
  ((interval m).filter (fun t => decide ((t-d)%2 = 0))).map (fun t => (t-d)/2)

def layer (m : ℕ) (d : ℤ) : List Tuple :=
  let l := coordinates m d
  l.flatMap fun a => l.flatMap fun b => l.map fun c => (a,b,c,d)

def ball (m : ℕ) (n : ℤ) : List Tuple :=
  ((interval m).flatMap (layer m)).filter (fun u => decide (norm u ≤ n))

theorem interval_mem {m : ℕ} {x : ℤ} (h : x^2 < ((m:ℤ)+1)^2) :
    x ∈ interval m := by
  have l : -(m:ℤ) ≤ x := by
    by_contra! e
    have z : x ≤ -((m:ℤ)+1) := by omega
    nlinarith
  have u : x ≤ (m:ℤ) := by
    by_contra! e
    have z : (m:ℤ)+1 ≤ x := by omega
    nlinarith
  rw [interval,List.mem_map]
  exact ⟨(x+m).toNat,by rw [List.mem_range]; omega,by omega⟩

theorem coordinate_mem {m : ℕ} {x d : ℤ} (h : (2*x+d)^2 < ((m:ℤ)+1)^2) :
    x ∈ coordinates m d := by
  rw [coordinates,List.mem_map]
  exact ⟨2*x+d,List.mem_filter.mpr ⟨interval_mem h,by rw [decide_eq_true_eq]; omega⟩,by omega⟩

theorem norm_four (a b c d : ℤ) :
    4*norm (a,b,c,d) = (2*a+d)^2+(2*b+d)^2+(2*c+d)^2+d^2 := by
  simp only [norm]; ring

theorem ball_mem {m : ℕ} {n : ℤ} {p : Tuple} (hn : 4*n < ((m:ℤ)+1)^2)
    (h : norm p ≤ n) : p ∈ ball m n := by
  rcases p with ⟨a,b,c,d⟩
  have e := norm_four a b c d
  have q := sq_nonneg (2*a+d)
  have r := sq_nonneg (2*b+d)
  have s := sq_nonneg (2*c+d)
  have t := sq_nonneg d
  apply List.mem_filter.mpr
  refine ⟨List.mem_flatMap.mpr ⟨d,interval_mem (by linarith),?_⟩,decide_eq_true h⟩
  exact List.mem_flatMap.mpr ⟨a,coordinate_mem (by linarith),
    List.mem_flatMap.mpr ⟨b,coordinate_mem (by linarith),
      List.mem_map.mpr ⟨c,coordinate_mem (by linarith),rfl⟩⟩⟩

def smallBall := ball 4 4
def largeBall := ball 6 11

theorem small_mem {p : Tuple} (h : norm p ≤ 4) : p ∈ smallBall :=
  ball_mem (by decide) h

theorem large_mem {p : Tuple} (h : norm p < 12) : p ∈ largeBall :=
  ball_mem (by decide) (by omega)

end Tuple


end
end ACSP.Hurwitz.Arithmetic
