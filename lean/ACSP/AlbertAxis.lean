import ACSP.OrthogonalTorus

/-! # The fixed point and the two local tests in type F₄ -/
namespace ACSP.Cayley.Double
open Matrix Hermitian QuaternionAlgebra
open scoped Matrix Quaternion
noncomputable section

variable {F D : Type} [Field F] [Ring D] [StarRing D] [Algebra F D]
    (B : QuaternionModel F D) {d : Fˣ}

def first (D : Type) [NonAssocRing D] : Mat D :=
  !![1,0,0; 0,0,0; 0,0,0]

local notation "ι" => over (F := F) D
local notation "H" => gram (D := D) (d : F)

omit [StarRing D] in
theorem first_sq : first D * first D = first D := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [first,Matrix.mul_apply,Fin.sum_univ_three]

theorem first_form : (first D)ᴴ * H = H * first D := by
  ext i j
  rw [mul_gram,gram_mul]
  fin_cases i <;> fin_cases j <;> simp [first]

theorem first_trace : tr B (first D) = 1 := by
  simp [tr,Fin.sum_univ_three,first,real]

def axis (d : Fˣ) : isometries (gram (D := D) (d:F)) :=
  reflect first_form first_sq

def exchange (d : Fˣ) : isometries (gram (D := D) (d:F)) :=
  let k : Mat D := !![0,1,0; 1,0,0; 0,0,1]
  have eq : k * k = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [k,Matrix.mul_apply,Fin.sum_univ_three]
  ⟨⟨k,k,eq,eq⟩,by
    change kᴴ * gram (D := D) (d:F) * k = gram (D := D) (d:F)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [k,gram,Matrix.mul_apply,Fin.sum_univ_three]⟩

variable [CharZero F]

include B in
theorem exchange_ne (d : Fˣ) : ¬ Commute (exchange (D := D) d) (axis d) := by
  intro h
  have e := congrArg (fun g => g.val.val 0 1) h.eq
  change ((!![0,1,0;1,0,0;0,0,1] : Mat D) * symm (first D)) 0 1 =
    (symm (first D) * (!![0,1,0;1,0,0;0,0,1] : Mat D)) 0 1 at e
  simp [Matrix.mul_apply,Fin.sum_univ_three,symm,first] at e
  have b := congrArg B.equiv e
  rw [map_neg,map_one] at b
  have r : -(1 : F) = 1 := congrArg QuaternionAlgebra.re b
  norm_num at r

omit [CharZero F] in
theorem rotation_comm {a b : F} (h : a^2 + (d:F)*b^2 = 1) :
    Commute (localRotation B h) (axis d) := by
  apply Subtype.ext
  apply Units.ext
  change ι (rot (d:F) a b) * symm (first D) = symm (first D) * ι (rot (d:F) a b)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_three,symm,first,over,rot]

variable {O : Type} [NonAssocRing O] [Module F O] [StarRing O]
    [IsScalarTower F O O] [SMulCommClass F O O] (C : Coordinates F D O)
    (S : ScalarStar F O)

theorem axis_noncentral (d : Fˣ) : C.subgroup B d S (axis d) ∉
    Subgroup.center (automorphisms (weights d) S) := by
  intro z
  have h := Subgroup.mem_center_iff.mp z (C.subgroup B d S (exchange d))
  rw [← map_mul,← map_mul] at h
  exact exchange_ne B d (C.faithful B d S h)

theorem axis_comm {a b : F} (h : a^2 + (d:F)*b^2 = 1) :
    Commute (C.subgroup B d S (localRotation B h)) (C.subgroup B d S (axis d)) :=
  (rotation_comm B h).map _

theorem axis_formula (d : Fˣ) (p : space (weights d) S) :
    ((C.subgroup B d S (axis d)).val p).val = Coordinates.symmetry (first O) p.val := by
  have e : C.join (first D) 0 = first O := by
    ext i j
    apply C.pair.injective
    rw [C.join_pair]
    fin_cases i <;> fin_cases j <;> simp [first,C.unit]
  rw [← e]
  exact C.subgroup_reflection B first_form (first_trace B) first_sq p

end
end ACSP.Cayley.Double
