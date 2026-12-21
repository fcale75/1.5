import ACSP.AlbertFiniteEntry

/-! # What a central product of two plane reflections implies -/
namespace ACSP.Cayley.Double.Corner
open Matrix Entries Module Hermitian
open scoped Matrix Quaternion
noncomputable section
variable {K O : Type} [NontriviallyNormedField K] [CharZero K]
    [NormedEntries O] [NormedSpace K O] [StarRing O]
    [IsScalarTower K O O] [SMulCommClass K O O]
    {d : Kˣ} {S : ScalarStar K O}
local notation "G" => automorphisms (weights d) S
local notation "J" => space (weights d) S
local notation "e" => (fun i : Fin 3 => (axisIn i 1 : J))
local notation "W" => weights d

open Coordinates
variable {D : Type} [Ring D] [StarRing D] [Algebra K D]
    (B : QuaternionModel K D) (C : Coordinates K D O)
local notation "H" => gram (D := D) (d:K)

theorem last_sign :
    C.subgroup B d S (reflect last_form last_sq) = coordinate_sign 2 := by
  have trl : tr B (lastAxis D) = 1 := by
    simp [tr,Fin.sum_univ_three,lastAxis,real]
  have join : C.join (lastAxis D) 0 = (e 2).val := by
    ext i j
    apply C.pair.injective
    rw [C.join_pair,e_val]
    fin_cases i <;> fin_cases j <;> simp [lastAxis,C.unit]
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  apply Subtype.ext
  rw [C.subgroup_reflection B last_form trl last_sq,join]
  exact (signAction_val (e 2) x).symm

include B in
theorem central_diagonal {Q : Mat D} (formQ : Qᴴ * H = H * Q) (sqQ : Q*Q = Q)
    (cen : reflect formQ sqQ * (reflect last_form last_sq)⁻¹ ∈ Subgroup.center (isometries H)) :
    Q 0 0 = Q 1 1 := by
  have he := Subgroup.mem_center_iff.mp cen (exchange d)
  let E : Mat D := !![0,1,0; 1,0,0; 0,0,1]
  have a : (E * (symm Q * symm (lastAxis D))) 0 1 =
      (symm Q * symm (lastAxis D) * E) 0 1 := congrArg (fun g => g.val.val 0 1) he
  simp [E,Matrix.mul_apply,Fin.sum_univ_three,symm,lastAxis] at a
  have : Nontrivial D := B.equiv.symm.injective.nontrivial
  apply smul_right_injective D (two_ne_zero : (2:K) ≠ 0)
  simp only [two_smul]
  first
  | exact sub_left_injective a.symm
  | exact sub_left_injective (neg_injective a.symm)
  | simpa [sub_eq_add_neg] using a.symm

end
end ACSP.Cayley.Double.Corner

