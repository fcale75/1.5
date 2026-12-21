import ACSP.AlbertLocalFive

/-! # Two norm-one quaternions parametrize the pointwise stabilizer of the five-space -/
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

abbrev unitPair (D : Type) [Ring D] [StarRing D] :=
  {a : D // star a * a = 1} × {b : D // star b * b = 1}

def fixesFive (d : Fˣ) (S : ScalarStar F O) : Set (automorphisms (weights d) S) :=
  {g | ∀ x ∈ cornerSpace C, g.val (block d S x) = block d S x}

omit [CharZero F] in
theorem fixesFive_iff (g : G) : g ∈ fixesFive C d S ↔
    g.val (e 0 - e 1) = e 0 - e 1 ∧ ∀ x, g.val (X (p x)) = X (p x) := by
  constructor
  · intro h
    change ∀ x ∈ cornerSpace C, g.val (block d S x) = block d S x at h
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
    exact ⟨diff,fix⟩
  rintro ⟨hd,hx⟩ v hv
  have eq : v.2 = p (C.pair v.2).2 := by
    apply C.pair.injective
    rw [pair_second]
    exact Prod.ext hv rfl
  have eq' : block d S v = v.1 • (e 0 - e 1) + X (p (C.pair v.2).2) := by
    rw [block_eq,smul_sub,← map_smul,← map_smul,smul_eq_mul,mul_one]
    exact congrArg (fun z => axisIn 0 v.1 - axisIn 1 v.1 + X z) eq
  rw [eq',map_add,map_smul,hd,hx]

def unitDiagonal (d : Fˣ) (z : unitPair D) : isometries (gram (D := D) (d : F)) :=
  (diagonal_pair (d := d) B _ _ z.1.property z.2.property).choose

omit [CharZero F] in
theorem unitDiagonal_val (z : unitPair D) :
    (unitDiagonal B d z).val.val = Matrix.diagonal ![z.2.val,z.1.val,1] :=
  (diagonal_pair (d := d) B _ _ z.1.property z.2.property).choose_spec

set_option maxHeartbeats 950000 in
theorem unitDiagonal_effect (z : unitPair D) :
    let t := C.subgroup B d S (unitDiagonal B d z)
    t ∈ fixesFive C d S ∧ t.val (Y 1) = Y (C.incl z.1.val) ∧ t.val (Z 1) = Z (C.incl z.2.val) := by
  dsimp only
  rw [fixesFive_iff]
  refine ⟨⟨?_,fun x => ?_⟩,?_,?_⟩ <;> apply diagonal_action C B _ _ (unitDiagonal_val B z)
  all_goals
    simp only [Submodule.coe_sub,off_val,e_val,Coordinates.last,column]
    first
    | (intro i j; fin_cases i <;> fin_cases j)
    | (intro i; fin_cases i)
  all_goals simp [lower,weights,C.conj,C.unit,pair_second,C.pair_incl,z.1.property,z.2.property]

def unitAction (d : Fˣ) (S : ScalarStar F O) (z : unitPair D) : fixesFive C d S :=
  ⟨C.subgroup B d S (unitDiagonal B d z),(unitDiagonal_effect C B z).1⟩

theorem unitAction_injective : Function.Injective (unitAction C B d S) := by
  intro z w h
  have eq := C.faithful B d S (congrArg Subtype.val h)
  have m := congrArg (fun u : isometries H => u.val.val) eq
  change (unitDiagonal B d z).val.val = (unitDiagonal B d w).val.val at m
  rw [unitDiagonal_val,unitDiagonal_val] at m
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · simpa using congrArg (fun a => a 1 1) m
  · simpa using congrArg (fun a => a 0 0) m

variable [Nontrivial O] (M : Composition F O)

include M in
theorem unitAction_surjective (ha : B.a ≠ 0) (hb : B.b ≠ 0) (nc : C.c ≠ 0) :
    Function.Surjective (unitAction C B d S) := by
  rintro ⟨g,h⟩
  obtain ⟨diff,fix⟩ := (fixesFive_iff C g).mp h
  obtain ⟨⟨a,ya⟩,⟨b,zb⟩⟩ := columns_in_plane C B ha hb nc g fix diff
  have ha := column_unit C g diff 1 (by decide) a ya
  have hb := column_unit C g diff 0 (by decide) b zb
  let z : unitPair D := (⟨a,ha⟩,⟨b,hb⟩)
  obtain ⟨hf,uy,uz⟩ := unitDiagonal_effect (d := d) (S := S) C B z
  obtain ⟨ud,ux⟩ := (fixesFive_iff C _).mp hf
  let u := unitDiagonal B d z
  let t := C.subgroup B d S u
  have same (x : J) (eq : g.val x = t.val x) : (t⁻¹*g).val x = x := by
    change t.val.symm (g.val x) = x
    rw [eq,t.val.symm_apply_apply]
  refine ⟨z,Subtype.ext ?_⟩
  exact (inv_mul_eq_one.mp (generators C M nc (t⁻¹*g)
    (same _ (diff.trans ud.symm)) (fun x => same _ ((fix x).trans (ux x).symm))
    (same _ (ya.trans uy.symm)) (same _ (zb.trans uz.symm))))

end
end ACSP.Cayley.Double.Corner.Local

