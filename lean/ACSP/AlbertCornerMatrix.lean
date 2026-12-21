import ACSP.AlbertCornerRotation
import ACSP.AlbertStabilizer

/-! # The matrix and column coordinates of a traceless block -/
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

def part (d : Fˣ) (S : ScalarStar F O) : (F × O) →ₗ[F] Mat D where
  toFun v := C.first (block d S v).val
  map_add' v w := by
    ext i j
    simp [Coordinates.first]
  map_smul' a v := by
    ext i j
    simp [Coordinates.first]

def tailCol (d : Fˣ) (S : ScalarStar F O) (v : F × O) : Col D :=
  column d (C.last (block d S v).val)

local notation "P" => part C d S
local notation "z" => tailCol C d S

omit [IsScalarTower F O O] [SMulCommClass F O O] [CharZero F] in
theorem part_form (v : F × O) : (P v)ᴴ * H = H * P v :=
  C.decode_form (block d S v)

omit [IsScalarTower F O O] [SMulCommClass F O O] [CharZero F] in
theorem part_ends (v : F × O) : P v * T = 0 ∧ T * P v = 0 := by
  have a (i : Fin 3) : P v i 2 = 0 := by
    change (C.pair ((block d S v).val i 2)).1 = _
    rw [block_val]
    fin_cases i <;> simp
  have b (j : Fin 3) : P v 2 j = 0 := by
    change (C.pair ((block d S v).val 2 j)).1 = _
    rw [block_val]
    fin_cases j <;> simp
  constructor <;> ext i j <;>
    simp [lastAxis,Matrix.mul_apply,Fin.sum_univ_three,a,b]

omit [IsScalarTower F O O] [SMulCommClass F O O] [CharZero F] in
theorem tail_eq (v : F × O) :
    z v = ![0,0,star ((d : F)⁻¹ • (C.pair v.2).2)] := by
  simp [tailCol,column,Coordinates.last,block_val]

omit [IsScalarTower F O O] [SMulCommClass F O O] [CharZero F] in
theorem rotate_tail (q : F) (v w x : F × O) :
    rotation q (P v) (P w) *ᵥ z x = z x := by
  have t : T *ᵥ z x = z x := by
    rw [tail_eq]
    funext i
    fin_cases i <;> simp [lastAxis,mulVec,dotProduct,Fin.sum_univ_three]
  rw [← t, mulVec_mulVec,rotation,Matrix.add_mul,last_sq,Matrix.smul_mul,Matrix.mul_assoc,
    (part_ends C w).1,Matrix.mul_zero,smul_zero,zero_add]

omit [IsScalarTower F O O] [SMulCommClass F O O] [CharZero F] in
theorem part_in (v : F × O) (mem : v.2 ∈ LinearMap.range C.incl) :
    C.join (P v) 0 = (block d S v).val := by
  apply C.in_plane
  obtain ⟨a,ha⟩ := mem
  have one : (1:O) ∈ LinearMap.range C.incl := ⟨1,C.incl_one⟩
  have t : v.1 • (1:O) ∈ LinearMap.range C.incl := (LinearMap.range C.incl).smul_mem v.1 one
  have x : star v.2 ∈ LinearMap.range C.incl := ⟨star a,by rw [← C.incl_star,ha]⟩
  intro i j
  rw [block_val]
  fin_cases i <;> fin_cases j <;> simp <;>
    first | exact t | exact x | exact ⟨a,ha⟩

omit [IsScalarTower F O O] [SMulCommClass F O O] [CharZero F] in
theorem first_face (a : F) :
    C.first (a • (e 0 + e 1)).val = a • E := by
  rw [Submodule.coe_smul_of_tower,Submodule.coe_add,e_val,e_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Coordinates.first,lastAxis,C.unit]

variable [Nontrivial O] (M : Composition F O)
local notation "R" => Orthogonal.reflect (form M)

omit [CharZero F] [IsScalarTower F O O] [SMulCommClass F O O] [Nontrivial O] in
theorem tail_sub (v x : F × O) (mem : v.2 ∈ LinearMap.range C.incl) (a : F) :
    z (x - a • v) = z x := by
  obtain ⟨y,hy⟩ := mem
  rw [tail_eq,tail_eq,Prod.snd_sub,Prod.smul_snd,map_sub,map_smul,← hy,C.pair_incl]
  simp

theorem polar (v x : F × O) :
    (block d S v).val * (block d S x).val + (block d S x).val * (block d S v).val =
      ((2 * form M v x) • (e 0 + e 1)).val := by
  have h : sq (block d S (v+x)) - sq (block d S v) - sq (block d S x) =
      (2 * form M v x) • (e 0 + e 1) := by
    rw [block_sq M,block_sq M,block_sq M]
    simp only [map_add,LinearMap.add_apply,form_symm M x v]
    module
  rw [← h,map_add]
  simp only [sq,Submodule.coe_sub,Submodule.coe_add,Matrix.add_mul,Matrix.mul_add]
  abel

theorem clifford (v x : F × O) (mem : v.2 ∈ LinearMap.range C.incl) :
    P v * P x + P x * P v = (2 * form M v x) • E := by
  rw [← first_face (d := d) (S := S) C,← polar M]
  have eq := C.off_product (P v) (P x) (C.last (block d S x).val)
  rw [part_in C v mem] at eq
  have j : C.join (P x) (C.last (block d S x).val) = (block d S x).val :=
    C.join_parts _
  rw [j] at eq
  rw [eq,C.first_join]

theorem part_square (v : F × O) (mem : v.2 ∈ LinearMap.range C.incl) :
    P v * P v = form M v v • E := by
  apply smul_right_injective (Mat D) (two_ne_zero : (2:F) ≠ 0)
  dsimp only
  rw [two_smul,clifford C M v v mem,smul_smul]

theorem part_reflect (v x : F × O) (mem : v.2 ∈ LinearMap.range C.incl)
    (nz : form M v v ≠ 0) : P v * P x = -(P (R v x) * P v) := by
  rw [Orthogonal.reflect_apply,map_sub,map_smul,Matrix.sub_mul,Matrix.smul_mul,part_square C M v mem,
    smul_smul,div_mul_eq_mul_div,div_mul_cancel₀ _ nz,← clifford (d := d) (S := S) C M v x mem]
  abel

end
end ACSP.Cayley.Double.Corner
