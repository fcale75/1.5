import ACSP.AlbertUnitary

/-! # The common reflection and rotation for the local quaternionic groups -/
namespace ACSP.Cayley.Double
open Matrix Topology LocalPower Hermitian
open scoped Matrix.Norms.Elementwise Matrix
noncomputable section

variable {K D : Type} [NontriviallyNormedField K] [Ring D] [StarRing D] [Algebra K D]
    (B : QuaternionModel K D) (d : Kˣ)
local notation "H" => gram (D := D) (d : K)

variable {O : Type} [NormedEntries O] [NormedSpace K O] [StarRing O] (C : Coordinates K D O)
    [IsScalarTower K O O] [SMulCommClass K O O] [CharZero K]
    {S : ScalarStar K O}
local notation "G" => automorphisms (weights d) S

def IsRotation {a b : K} (_h : a^2 + (d : K) * b^2 = 1) (t : G) : Prop :=
  ∀ p, (t.val p).val = scalarProduct (rot (d:K) a b) (rot (d:K) a (-b)) p.val

theorem rotation_image {a b : K} {h : a^2 + (d:K)*b^2 = 1} {t : G}
    (ht : IsRotation d h t) :
    C.subgroup B d S (localRotation B h) = t := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro p
  exact Subtype.ext ((common_rotation B C h p).trans (ht p).symm)

include C B in
theorem rotation_commutes {a b : K} {h : a^2 + (d:K)*b^2 = 1} {t s : G}
    (ht : IsRotation d h t) (hs : IsAxis s) : Commute t s := by
  rw [← rotation_image B d C ht,← C.unique_axis B hs]
  exact axis_comm B C S h

include C B in
theorem axis_order {s : G} (hs : IsAxis s) : s * s = 1 := by
  rw [← C.unique_axis B hs,← map_mul]
  have i : axis (D := D) d * axis d = 1 := by
    exact (show axis (D := D) d * (axis d)⁻¹ = 1 from mul_inv_cancel _)
  rw [i,map_one]

include C B in
theorem axis_outside_center {s : G} (hs : IsAxis s) : s ∉ Subgroup.center G := by
  rw [← C.unique_axis B hs]
  exact axis_noncentral B C S d

variable [CompleteSpace K] [FiniteDimensional K O]

namespace Coordinates

omit [CharZero K] in
theorem axis_image :
    (C.unitary B d).image (axis d) = (pointSign d S).val := by
  rw [C.unitary_image,sign_matrix]
  change C.join (symm (Double.first D)) 0 = _
  rw [C.join_symm]
  have e : C.join (Double.first D) 0 = Double.first O := by
    ext i j
    apply C.pair.injective
    rw [C.join_pair]
    fin_cases i <;> fin_cases j <;> simp [Double.first,C.unit]
  rw [e]

theorem conjugate_image (g : isometries H) :
    (C.unitary B d).image (g * axis d * g⁻¹) =
      ((C.subgroup B d S g).val (pointSign d S)).val := by
  have e : (g * axis d * g⁻¹).val.val = symm (conjugate g.val (Double.first D)) := by
    change g.val.val * symm (Double.first D) * g.val.inv = _
    simp only [symm,conjugate,Matrix.mul_sub,Matrix.mul_add,Matrix.sub_mul,Matrix.add_mul,
      Matrix.mul_one,g.val.val_inv]
  rw [C.unitary_image,e,C.join_symm,sign_moved]
  have b : (moved (C.subgroup B d S g)).val =
      C.join (conjugate g.val (Double.first D)) 0 := C.on_base B d S g
  rw [b]

end Coordinates
end
end ACSP.Cayley.Double
