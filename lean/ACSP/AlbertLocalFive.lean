import ACSP.AlbertLocalColumns

/-! # The pointwise stabilizer belongs to the quaternionic plane, including the split case -/
namespace ACSP.Cayley.Double.Corner.Local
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
variable {D : Type} [Ring D] [StarRing D] [Algebra F D]
    (C : Coordinates F D O) (B : QuaternionModel F D)
local notation "p" => second C

open scoped Matrix
open Coordinates
local notation "H" => gram (D := D) (d : F)

omit [CharZero F] in
include B in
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
    have ra := (B.comm a).eq.trans ha
    have rb := (B.comm b).eq.trans hb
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
  obtain ⟨u,hu⟩ := diagonal_pair (d := d) B a b ha hb
  refine ⟨u,?_,fun x => ?_,?_,?_⟩ <;> apply diagonal_action C B u _ hu
  all_goals
    simp only [Submodule.coe_sub,off_val,e_val,Coordinates.last,column]
    first
    | (intro i j; fin_cases i <;> fin_cases j)
    | (intro i; fin_cases i)
  all_goals simp [lower,weights,C.conj,C.unit,pair_second,C.pair_incl,ha,hb]

theorem column_unit (g : G) (diff : g.val (e 0 - e 1) = e 0 - e 1)
    (i : Fin 3) (hi : i ≠ 2) (a : D)
    (im : g.val (offIn i 2 hi 1) = offIn i 2 hi (C.incl a)) :
    star a * a = 1 := by
  have ax := diff_axes g diff
  have sq1 : sq (offIn i 2 hi 1 : J) = d.val⁻¹ • (e i + e 2) := by
    apply Subtype.ext
    simp only [sq,Submodule.coe_smul_of_tower,Submodule.coe_add,e_val,off_val]
    ext j k
    fin_cases i <;> first | exact (hi rfl).elim | fin_cases j <;> fin_cases k <;> simp [Matrix.mul_apply,Fin.sum_univ_succ,lower,weights]
  have t := g.property (offIn i 2 hi 1)
  rw [im,sq1,map_smul,map_add,ax,ax] at t
  have h := congrArg (fun x : J => x.val 2 2) t
  have r : d.val⁻¹ • (1:O) = d.val⁻¹ • (star (C.incl a) * C.incl a) := by
    simp only [sq,Submodule.coe_smul_of_tower,Submodule.coe_add,e_val,off_val] at h
    fin_cases i <;> first | exact (hi rfl).elim | simpa [Matrix.mul_apply,Fin.sum_univ_succ,lower,weights,smul_mul_assoc] using h
  apply (show Function.Injective C.incl from fun x y h =>
    congrArg Prod.fst ((C.pair_incl x).symm.trans ((congrArg C.pair h).trans (C.pair_incl y))))
  rw [← C.incl_mul,← C.incl_star,C.incl_one]
  exact (smul_right_injective O (inv_ne_zero d.ne_zero) r).symm

variable [Nontrivial O] (M : Composition F O)

include M in
theorem five_stabilizer (ha : B.a ≠ 0) (hb : B.b ≠ 0) (nc : C.c ≠ 0)
    (g : G) (h : ∀ x ∈ cornerSpace C, g.val (block d S x) = block d S x) :
    ∃ u, g = C.subgroup B d S u := by
  have diff : g.val (e 0 - e 1) = e 0 - e 1 := by
    have mem : ((1,0) : F × O) ∈ cornerSpace C := by
      change (C.pair 0).1 = 0
      rw [map_zero]; rfl
    simpa [block_eq] using h (1,0) mem
  have fix (x : D) : g.val (X (p x)) = X (p x) := by
    have mem : ((0,p x) : F × O) ∈ cornerSpace C := by
      change (C.pair (p x)).1 = 0
      rw [pair_second]
    simpa [block_eq] using h (0,p x) mem
  obtain ⟨⟨a,ya⟩,⟨b,zb⟩⟩ := columns_in_plane C B ha hb nc g fix diff
  have ha := column_unit C g diff 1 (by decide) a ya
  have hb := column_unit C g diff 0 (by decide) b zb
  obtain ⟨u,ud,ux,uy,uz⟩ := diagonal_on_generators (d := d) (S := S) C B a b ha hb
  let t := C.subgroup B d S u
  have same (x : J) (eq : g.val x = t.val x) : (t⁻¹*g).val x = x := by
    change t.val.symm (g.val x) = x
    rw [eq,t.val.symm_apply_apply]
  refine ⟨u,?_⟩
  exact (inv_mul_eq_one.mp (generators C M nc (t⁻¹*g)
    (same _ (diff.trans ud.symm)) (fun x => same _ ((fix x).trans (ux x).symm))
    (same _ (ya.trans uy.symm)) (same _ (zb.trans uz.symm)))).symm

end
end ACSP.Cayley.Double.Corner.Local
