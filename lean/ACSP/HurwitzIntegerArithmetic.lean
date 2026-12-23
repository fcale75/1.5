import ACSP.HurwitzMiddleBound

/-!
# Integer arithmetic for the neighbour checks

Use the integral basis 1,i,j,σ. All four entries are unrestricted
integers. In particular division by n is exact precisely when it
is exact in every coordinate.
-/
namespace ACSP.Hurwitz.Arithmetic
noncomputable section
open Quaternion

abbrev Tuple := ℤ × ℤ × ℤ × ℤ

namespace Tuple

def val (p : Tuple) := coord p.1 p.2.1 p.2.2.1 p.2.2.2

def add (p q : Tuple) : Tuple :=
  (p.1+q.1,p.2.1+q.2.1,p.2.2.1+q.2.2.1,p.2.2.2+q.2.2.2)

def sub (p q : Tuple) : Tuple :=
  (p.1-q.1,p.2.1-q.2.1,p.2.2.1-q.2.2.1,p.2.2.2-q.2.2.2)

def conj (p : Tuple) : Tuple := (p.1+p.2.2.2,-p.2.1,-p.2.2.1,-p.2.2.2)

def prod (p q : Tuple) : Tuple :=
  let (a,b,c,d) := p
  let (e,f,g,l) := q
  (a*e-b*f-c*g-b*g+c*f-b*l-d*g-d*l,
   a*f+b*e-b*g+c*f+c*l+d*f-d*g,
   a*g+c*e-b*g+c*f-b*l+c*l+d*f,
   a*l+d*e+2*b*g-2*c*f+b*l-c*l-d*f+d*g+d*l)

def tr (p : Tuple) : ℤ := 2*p.1+p.2.2.2

def norm (p : Tuple) : ℤ :=
  let (a,b,c,d) := p
  a*a+b*b+c*c+d*(a+b+c+d)

def scale (p : Tuple) (n : ℤ) : Tuple := (n*p.1,n*p.2.1,n*p.2.2.1,n*p.2.2.2)
def divide (p : Tuple) (n : ℤ) : Tuple := (p.1/n,p.2.1/n,p.2.2.1/n,p.2.2.2/n)

theorem integral (p : Tuple) : val p ∈ order := ⟨_,_,_,_,rfl⟩

theorem of_order {x : Q} (h : x ∈ order) : ∃ p, val p = x := by
  obtain ⟨a,b,c,d,rfl⟩ := h
  exact ⟨(a,b,c,d),rfl⟩

theorem value_add (p q : Tuple) : val (add p q) = val p + val q := by
  apply Quaternion.ext <;> simp [val,coord,add] <;> ring

theorem value_sub (p q : Tuple) : val (sub p q) = val p - val q := by
  apply Quaternion.ext <;> simp [val,coord,sub] <;> ring

theorem value_conj (p : Tuple) : val (conj p) = star (val p) := by
  apply Quaternion.ext <;> simp [val,coord,conj] <;> ring

theorem value_prod (p q : Tuple) : val (prod p q) = val p * val q := by
  rcases p with ⟨a,b,c,d⟩
  rcases q with ⟨e,f,g,l⟩
  exact (coord_mul a b c d e f g l).symm

theorem value_scale (p : Tuple) (n : ℤ) : val (scale p n) = ((n:ℚ):Q) * val p := by
  apply Quaternion.ext <;> simp [val,coord,scale] <;> ring

theorem value_tr (p : Tuple) : (tr p : ℚ) = 2*(val p).re := by
  simp [tr,val,coord]; ring

theorem value_norm (p : Tuple) : (norm p : ℚ) = normSq (val p) := by
  rcases p with ⟨a,b,c,d⟩
  simp [norm,val,coord,normSq_def']; ring

theorem injective : Function.Injective val := by
  rintro ⟨a,b,c,d⟩ ⟨e,f,g,l⟩ h
  have z := value_sub (a,b,c,d) (e,f,g,l)
  rw [h,sub_self] at z
  obtain ⟨a1,b1,c1,d1⟩ := coord_zero (a := a-e) (b := b-f) (c := c-g) (d := d-l) z
  rw [sub_eq_zero.mp a1,sub_eq_zero.mp b1,sub_eq_zero.mp c1,sub_eq_zero.mp d1]

theorem divide_scale (p : Tuple) {n : ℤ} (hn : n ≠ 0) : divide (scale p n) n = p := by
  simp [scale,divide,Int.mul_ediv_cancel_left _ hn]

end Tuple


end
end ACSP.Hurwitz.Arithmetic
