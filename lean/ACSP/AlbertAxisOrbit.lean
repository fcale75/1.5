import ACSP.AlbertLastColumn

/-! # The orbit of the third diagonal idempotent under quaternionic planes -/
namespace ACSP.Cayley.Double.Corner
open Matrix Entries Module
noncomputable section
variable {F O : Type} [Field F] [CharZero F] [NonAssocRing O] [Module F O] [StarRing O]
    [IsScalarTower F O O] [SMulCommClass F O O]
    {d : Fˣ} {S : ScalarStar F O}
local notation "J" => space (weights d) S
local notation "G" => automorphisms (weights d) S
local notation "e" => (fun i : Fin 3 => (axisIn i 1 : J))

open Hermitian Coordinates
open scoped Matrix
variable {D : Type} [DivisionRing D] [StarRing D] [Algebra F D] (B : QuaternionModel F D)
    (C : Coordinates F D O) (M : Composition F O)
local notation "H" => gram (D := D) (d:F)
local notation "W" => weights d

variable [Nontrivial O]

omit [IsScalarTower F O O] [SMulCommClass F O O] [CharZero F] in
theorem norm_incl (y : D) : M.norm (C.incl y) = B.nrd y := by
  apply smul_left_injective F (one_ne_zero : (1:O) ≠ 0)
  dsimp only
  rw [← M.norm_eq,C.incl_star,C.incl_mul,← B.nrd_scalar,Algebra.algebraMap_eq_smul_one,
    map_smul,C.incl_one]

theorem axis_to_projector (x : Fin 3 → O) (z : Fin 3 → D) (hz : ∀ i, C.incl (z i) = x i)
    (nl : columnLength M W x ≠ 0) (y : D) (ny : B.nrd y = d.val / columnLength M W x) :
    ∃ u : isometries H, ((C.subgroup B d S u).val (e 2)).val = projector M W x := by
  let l := columnLength M W x
  have length : ∑ i, (W i : F) • (star (z i * y) * (z i * y)) = algebraMap F D d.val := by
    have r (i) : star (z i * y) * (z i * y) = (M.norm (x i) * (d.val / l)) • (1:D) := by
      rw [norm_preimage C M,← C.incl_mul,hz,M.norm_mul,norm_incl B C M,ny]
    simp only [r,smul_smul,← Finset.sum_smul,← mul_assoc,← Finset.sum_mul]
    change (l * (d.val / l)) • (1:D) = _
    rw [mul_div_cancel₀ _ nl,Algebra.algebraMap_eq_smul_one]
  obtain ⟨u,hu⟩ := last_column (d := d) B (fun i => z i * y) length
  refine ⟨u,Matrix.ext fun i j => ?_⟩
  rw [axis_action,last_conjugate,hu,hu,star_mul,← mul_assoc,mul_assoc (z i) y,
    ← B.nrd_scalar,Algebra.algebraMap_eq_smul_one,mul_smul_comm,mul_one,
    smul_mul_assoc,smul_smul,ny,map_smul,← C.incl_mul,← C.incl_star,hz,hz]
  have c : (W j : F) / d.val * (d.val / l) = (W j : F) / l := by
    rw [← mul_div_assoc,div_mul_cancel₀ _ d.ne_zero]
  rw [c]
  rfl

variable [FiniteDimensional F O] (ξ : F →+* ℝ)
    (pos : ∀ ν : F →+* ℝ, ∀ x : O, x ≠ 0 → 0 < ν (M.norm x))

include pos ξ in
theorem axis_chart (neg : ξ d.val < 0) (other : ∀ ν : F →+* ℝ, ν ≠ ξ → 0 < ν d.val)
    (g : G) : ∃ x : Fin 3 → O, x 2 = M.re (x 2) • (1:O) ∧
      columnLength M W x ≠ 0 ∧ (∀ ν : F →+* ℝ, 0 < ν (d.val / columnLength M W x)) ∧
      projector M W x = (g.val (e 2)).val := by
  let p := g.val (e 2)
  let t := fun i => M.re (p.val i i)
  let x := fun i => p.val i 2
  have pp : p.val * p.val = p.val :=
    congrArg Subtype.val ((g.property (e 2)).symm.trans (congrArg g.val axis_sq))
  have tr : t 0 + t 1 + t 2 = 1 := by
    have q := trace_preserved M g (e 2)
    have rz : M.re 0 = 0 := by simpa using scalar_re M 0
    have ro : M.re 1 = 1 := by simpa using scalar_re M 1
    simpa only [e_val,single_apply,ite_true,ite_false,rz,ro,zero_add,Fin.reduceEq,not_false_eq_true,
      and_self,false_and,true_and,and_false] using q
  have pt (ν : F →+* ℝ) : 0 < ν (t 2) := axis_positive M ξ pos neg other g ν
  have nt := (map_ne_zero ξ).mp (pt ξ).ne'
  obtain ⟨n,h⟩ := column_chart M p.property pp (scalar_entry M p) tr 2 nt
  refine ⟨x,scalar_entry M p 2,n,fun ν => ?_,h⟩
  have scaled : d.val * M.norm (x 2) = columnLength M W x * t 2 := by
    have diag : ((W 2 : F) / columnLength M W x) * M.norm (x 2) = t 2 := by
      apply smul_left_injective F (one_ne_zero : (1:O) ≠ 0)
      dsimp only
      rw [← smul_smul,← M.norm_eq]
      change projector M W x 2 2 = M.re (p.val 2 2) • (1:O)
      rw [show projector M W x = p.val from h,← scalar_entry M p]
    change (d.val / columnLength M W x) * M.norm (x 2) = t 2 at diag
    rw [div_mul_eq_mul_div,div_eq_iff n,mul_comm (t 2)] at diag
    exact diag
  have nx : x 2 ≠ 0 := by
    intro z
    apply nt
    change M.re (x 2) = 0
    rw [z]
    simpa using scalar_re M 0
  have eq : d.val / columnLength M W x = t 2 / M.norm (x 2) := by
    rw [div_eq_div_iff n ((map_ne_zero ξ).mp (pos ξ _ nx).ne'),scaled,mul_comm]
  rw [eq,map_div₀]
  exact div_pos (pt ν) (pos ν _ nx)

end
end ACSP.Cayley.Double.Corner
