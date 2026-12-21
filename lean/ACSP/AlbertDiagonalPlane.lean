import ACSP.AlbertPlaneColumns

/-! # The diagonal quaternionic subgroup on the Albert algebra -/
namespace ACSP.Cayley.Double.Corner
open Matrix Entries Module
noncomputable section
variable {F O : Type} [Field F] [CharZero F] [NonAssocRing O] [Module F O] [StarRing O]
    [IsScalarTower F O O] [SMulCommClass F O O]
    {d : Fˣ} {S : ScalarStar F O}
local notation "J" => space (weights d) S
local notation "G" => automorphisms (weights d) S
local notation "e" => (fun i : Fin 3 => (axisIn i 1 : J))
local notation "X" => (offIn 0 1 (by decide) : O →ₗ[F] J)
local notation "Y" => (offIn 1 2 (by decide) : O →ₗ[F] J)
local notation "Z" => (offIn 0 2 (by decide) : O →ₗ[F] J)


open Hermitian
variable {D : Type} [DivisionRing D] [StarRing D] [Algebra F D]
    (C : Coordinates F D O) (B : QuaternionModel F D)
local notation "p" => second C


open scoped Matrix
open Coordinates
local notation "H" => gram (D := D) (d : F)

omit [CharZero F] in
theorem diagonal_pair (a b : D) (ha : star a * a = 1) (hb : star b * b = 1) :
    ∃ u : isometries H, u.val.val = Matrix.diagonal ![b,a,1] := by
  let v := Matrix.diagonal ![b,a,1]
  let w := Matrix.diagonal ![star b,star a,1]
  have l : w * v = 1 := by
    rw [show w = Matrix.diagonal ![star b,star a,1] from rfl,
      show v = Matrix.diagonal ![b,a,1] from rfl,diagonal_mul_diagonal,← diagonal_one]
    congr 1
    funext i
    fin_cases i <;> simp [ha,hb]
  have r : v * w = 1 := by
    have ra := mul_eq_one_comm.mp ha
    have rb := mul_eq_one_comm.mp hb
    unfold v w
    rw [diagonal_mul_diagonal,← diagonal_one]
    congr 1
    funext i
    fin_cases i <;> simp [ra,rb]
  refine ⟨⟨⟨v,w,r,l⟩,?_⟩,rfl⟩
  change vᴴ * H * v = H
  ext i j
  fin_cases i <;> fin_cases j <;> simp [v,gram,Matrix.mul_apply,Fin.sum_univ_three,ha,hb]

theorem diagonal_action (u : isometries H) (v : Fin 3 → D) (hu : u.val.val = Matrix.diagonal v)
    (x y : J)
    (mat : ∀ i j, v i * (C.pair (x.val i j)).1 = (C.pair (y.val i j)).1 * v j)
    (col : ∀ i, v i * column d (C.last x.val) i = column d (C.last y.val) i) :
    (C.subgroup B d S u).val x = y := by
  apply Subtype.ext
  change C.encode d (act u.val (C.decode d x.val)) = _
  refine Eq.trans ?_ (C.encode_decode y.property)
  apply congrArg (C.encode d)
  apply Prod.ext
  · have cm : u.val.val * C.first x.val = C.first y.val * u.val.val := by
      ext i j
      rw [hu,diagonal_mul,mul_diagonal]
      exact mat i j
    change u.val.val * C.first x.val * u.val.inv = C.first y.val
    rw [cm,Matrix.mul_assoc,u.val.val_inv,Matrix.mul_one]
  change u.val.val *ᵥ column d (C.last x.val) = column d (C.last y.val)
  funext i
  rw [hu,mulVec_diagonal]
  exact col i

set_option maxHeartbeats 950000 in
theorem diagonal_on_generators (a b : D) (ha : star a * a = 1) (hb : star b * b = 1) :
    ∃ u : isometries H, let t := (C.subgroup B d S u).val; (t (e 0 - e 1) = e 0 - e 1) ∧ (∀ x, t (X (p x)) = X (p x)) ∧
      t (Y 1) = Y (C.incl a) ∧ t (Z 1) = Z (C.incl b) := by
  obtain ⟨u,hu⟩ := diagonal_pair (d := d) a b ha hb
  refine ⟨u,?_,fun x => ?_,?_,?_⟩ <;> apply diagonal_action C B u _ hu
  all_goals
    simp only [Submodule.coe_sub,off_val,e_val,Coordinates.last,column]
    first
    | (intro i j; fin_cases i <;> fin_cases j)
    | (intro i; fin_cases i)
  all_goals simp [lower,weights,C.conj,C.unit,pair_second,C.pair_incl,ha,hb]

end
end ACSP.Cayley.Double.Corner
