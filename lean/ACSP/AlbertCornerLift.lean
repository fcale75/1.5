import ACSP.AlbertCornerMatrix

/-! # Lifting two reflections to the same quaternionic plane -/
namespace ACSP.Cayley.Double.Corner
open Matrix Entries Module Hermitian Coordinates
open scoped Matrix
noncomputable section
variable {F O : Type} [Field F] [CharZero F] [NonAssocRing O] [Module F O] [StarRing O]
    [IsScalarTower F O O] [SMulCommClass F O O]
    {d : Fˣ} {S : ScalarStar F O}
local notation "J" => space (weights d) S
local notation "G" => automorphisms (weights d) S
local notation "e" => (fun i : Fin 3 => (axisIn i 1 : J))
variable {D : Type} [Ring D] [StarRing D] [Algebra F D] (C : Coordinates F D O)
local notation "T" => lastAxis D
local notation "E" => (1 - lastAxis D)
local notation "H" => gram (D := D) (d : F)

variable [Nontrivial O] (M : Composition F O) (B : QuaternionModel F D)
local notation "P" => part C d S
local notation "z" => tailCol C d S
local notation "R" => Orthogonal.reflect (form M)

theorem rotate_block (v w : F × O) (mv : v.2 ∈ LinearMap.range C.incl)
    (mw : w.2 ∈ LinearMap.range C.incl) (nv : form M v v ≠ 0)
    (eq : form M w w = form M v v) :
    ∃ a : isometries H, ∀ x, (C.subgroup B d S a).val (block d S x) =
      block d S (R v (R w x)) := by
  have vp := part_ends (d := d) (S := S) C v
  have wp := part_ends (d := d) (S := S) C w
  have ww := part_square (d := d) (S := S) C M w mw
  rw [eq] at ww
  obtain ⟨a,ha⟩ := rotation_exists (d := d) B nv (part_square C M v mv) ww
    vp.1 vp.2 wp.1 wp.2 (part_form C v) (part_form C w)
  refine ⟨a,fun x => ?_⟩
  have cm : a.val.val * P x = P (R v (R w x)) * a.val.val := by
    rw [ha]
    exact rotation_commutes (part_reflect C M v (R w x) mv nv)
      (part_reflect C M w x mw (eq.trans_ne nv)) (part_ends C x).2 (part_ends C _).1
  apply Subtype.ext
  change C.encode d (act a.val (C.decode d (block d S x).val)) = _
  refine Eq.trans ?_ (C.encode_decode (block d S (R v (R w x))).property)
  apply congrArg (C.encode d)
  apply Prod.ext
  · change a.val.val * P x * a.val.inv = P (R v (R w x))
    rw [cm,Matrix.mul_assoc,a.val.val_inv,Matrix.mul_one]
  change a.val.val *ᵥ z x = z (R v (R w x))
  rw [ha,rotate_tail,Orthogonal.reflect_apply,tail_sub C v _ mv,Orthogonal.reflect_apply,
    tail_sub C w _ mw]


end
end ACSP.Cayley.Double.Corner
