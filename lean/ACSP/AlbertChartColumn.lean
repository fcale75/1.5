import ACSP.AlbertChartPair

/-! # The affine charts of the orbit and the effect of rescaling -/
namespace ACSP.Cayley.Double.Corner
open Hermitian Arithmetic NumberField IsDedekindDomain Module Entries
open scoped Matrix Quaternion
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
local notation "K" => v.adicCompletion F
variable {O : Type} [NormedEntries O] [NormedSpace (v.adicCompletion F) O] [StarRing O]
    [IsScalarTower (v.adicCompletion F) O O] [SMulCommClass (v.adicCompletion F) O O]
    [Nontrivial O] [FiniteDimensional (v.adicCompletion F) O]
    {d : (v.adicCompletion F)ˣ} {S : ScalarStar (v.adicCompletion F) O}
    (M : Composition (v.adicCompletion F) O) (dim : finrank (v.adicCompletion F) O = 8)
    (nd : M.Nondegenerate)
local notation "G" => automorphisms (weights d) S
local notation "J" => space (weights d) S
local notation "e" => (fun i : Fin 3 => (axisIn i 1 : J))
local notation "R" => Orthogonal.reflect (form M)

open Matrix Coordinates Topology Filter
open scoped Matrix.Norms.Elementwise
local notation "W" => weights d

theorem local_axis_trace (g : G) :
    let t := fun i => M.re ((g.val (e 2)).val i i)
    t 0 + t 1 + t 2 = 1 := by
  have q := trace_preserved M g (e 2)
  have rz : M.re 0 = 0 := by simpa using scalar_re M 0
  have ro : M.re 1 = 1 := by simpa using scalar_re M 1
  simpa only [e_val,single_apply,ite_true,ite_false,rz,ro,zero_add,Fin.reduceEq,not_false_eq_true,
    and_self,false_and,true_and,and_false] using q

theorem local_chart_column (g : G) (i : Fin 3)
    (hi : M.re ((g.val (e 2)).val i i) ≠ 0) :
    let x := fun j => (g.val (e 2)).val j i
    columnLength M W x ≠ 0 ∧ projector M W x = (g.val (e 2)).val := by
  let p := g.val (e 2)
  have pp : p.val * p.val = p.val :=
    congrArg Subtype.val ((g.property (e 2)).symm.trans (congrArg g.val axis_sq))
  exact column_chart M p.property pp (scalar_entry M p) (local_axis_trace v M g) i hi

omit [FiniteDimensional (v.adicCompletion F) O] in
theorem rescale_column (x : Fin 3 → O) {i j k : Fin 3}
    (real : x i = M.re (x i) • (1:O)) (ni : M.re (x i) ≠ 0)
    (nl : columnLength M W x ≠ 0) (nj : M.norm (M.pure (x j)) ≠ 0)
    (gram : M.pureGram (x j) (x k) ≠ 0) :
    let y := fun l => projector M W x l i
    M.re (y i) ≠ 0 ∧ M.norm (M.pure (y j)) ≠ 0 ∧ M.pureGram (y j) (y k) ≠ 0 := by
  let a := ((W i).val / columnLength M W x) * M.re (x i)
  have na : a ≠ 0 := mul_ne_zero (div_ne_zero (W i).ne_zero nl) ni
  have col (l : Fin 3) : projector M W x l i = a • x l := by
    rw [projector,Matrix.of_apply,real,M.scalar,star_one,mul_smul_comm,mul_one,smul_smul]
  dsimp only
  rw [col i,col j,col k,M.re_smul,M.pure_smul,M.norm_smul]
  refine ⟨mul_ne_zero na ni,mul_ne_zero (pow_ne_zero _ na) nj,?_⟩
  have eq : M.pureGram (a • x j) (a • x k) = a^4 * M.pureGram (x j) (x k) := by
    simp only [Composition.pureGram,map_smul,LinearMap.smul_apply,smul_eq_mul]
    ring
  rw [eq]
  exact mul_ne_zero (pow_ne_zero _ na) gram

end
end ACSP.Cayley.Double.Corner

