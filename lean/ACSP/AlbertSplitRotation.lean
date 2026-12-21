import ACSP.AlbertScalarConjugation

/-! # Split rotations on the last two coordinates of the Albert algebra

With d = -r², the eigenvectors (r,1) and (-r,1) have eigenvalues
t and t⁻¹. The formulas work over arbitrary rings where 2 and r are units. -/
namespace ACSP.Cayley.Double.ScalarConjugation
open Matrix
noncomputable section

structure Parameters (R : Type) [CommRing R] where
  root : Rˣ
  half : R
  twice : half + half = 1

namespace Parameters
variable {R : Type} [CommRing R] (P : Parameters R) (t u : Rˣ)

def even : R := P.half * (t.val + t.inv)
def odd : R := P.half * (t.val - t.inv)
def weight : Fin 3 → R := ![1,1,-P.root.val^2]

theorem sum : P.even t + P.odd t = t.val := by
  unfold even odd
  linear_combination t.val * P.twice

theorem difference : P.even t - P.odd t = t.inv := by
  unfold even odd
  linear_combination t.inv * P.twice

theorem even_mul : P.even (t*u) = P.even t * P.even u + P.odd t * P.odd u := by
  change P.half * (t.val*u.val + u.inv*t.inv) = _
  rw [← P.sum t,← P.sum u,← P.difference t,← P.difference u]
  linear_combination (P.even t * P.even u + P.odd t * P.odd u) * P.twice

theorem odd_mul : P.odd (t*u) = P.odd t * P.even u + P.even t * P.odd u := by
  change P.half * (t.val*u.val - u.inv*t.inv) = _
  rw [← P.sum t,← P.sum u,← P.difference t,← P.difference u]
  linear_combination (P.odd t * P.even u + P.even t * P.odd u) * P.twice

def mat : Mat R :=
  !![1,0,0; 0,P.even t,P.root.val*P.odd t; 0,P.root.inv*P.odd t,P.even t]

theorem mat_one : P.mat 1 = 1 := by
  have e : P.even 1 = 1 := by
    change P.half * (1+1) = 1
    rw [mul_add,mul_one,P.twice]
  have o : P.odd 1 = 0 := by
    change P.half * (1-1) = 0
    rw [sub_self,mul_zero]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat,e,o]

theorem mat_mul : P.mat (t*u) = P.mat t * P.mat u := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mat,Matrix.mul_apply,Fin.sum_univ_three,even_mul,odd_mul] <;>
    first | ring1 | linear_combination -P.odd t * P.odd u * P.root.val_inv

def rotation : Rˣ →* (Mat R)ˣ where
  toFun t := ⟨P.mat t,P.mat t⁻¹,by rw [← mat_mul,mul_inv_cancel,mat_one],
    by rw [← mat_mul,inv_mul_cancel,mat_one]⟩
  map_one' := Units.ext P.mat_one
  map_mul' t u := Units.ext (P.mat_mul t u)

theorem orthogonal : isometry P.weight (P.rotation t) := by
  intro i j
  have e : P.even t⁻¹ = P.even t := by
    change P.half * (t.inv+t.val) = P.half * (t.val+t.inv)
    rw [add_comm]
  have o : P.odd t⁻¹ = -P.odd t := by
    change P.half * (t.inv-t.val) = -(P.half * (t.val-t.inv))
    ring
  change P.weight i * P.mat t i j = P.weight j * P.mat t⁻¹ j i
  fin_cases i <;> fin_cases j <;> simp [mat,weight,e,o] <;>
    first | ring1 | linear_combination -P.root.val * P.odd t * P.root.val_inv
          | linear_combination P.root.val * P.odd t * P.root.val_inv

variable {S : Type} [CommRing S]

def map (f : R →+* S) : Parameters S :=
  ⟨Units.map f.toMonoidHom P.root,f P.half,by rw [← map_add,P.twice,map_one]⟩

theorem mat_map (f : R →+* S) (i j : Fin 3) :
    f (P.mat t i j) = (P.map f).mat (Units.map f.toMonoidHom t) i j := by
  fin_cases i <;> fin_cases j <;>
    simp [mat,even,odd,map,Units.map]

theorem map_comp {T : Type} [CommRing T] (f : R →+* S) (g : S →+* T) :
    (P.map f).map g = P.map (g.comp f) := rfl

variable {O V : Type} [NonAssocRing O] [NonAssocRing V] [Module R O] [Module S V]

theorem natural (f : R →+* S) (l : O →+ V)
    (hl : ∀ r x, l (r • x) = f r • l x) (x : Mat O) :
    (act (P.rotation t) x).map l =
      act ((P.map f).rotation (Units.map f.toMonoidHom t)) (x.map l) := by
  ext i j
  change l (∑ k, (P.mat t⁻¹ k j) • ∑ m, (P.mat t i m) • x m k) = _
  simp only [map_sum,hl,mat_map]
  rfl

end Parameters
end
end ACSP.Cayley.Double.ScalarConjugation
