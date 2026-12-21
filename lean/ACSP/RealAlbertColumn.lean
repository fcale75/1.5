import ACSP.RealAlbertAxis
import ACSP.AlbertChartAction

/-! # Reading a normalized column from a translate of the last axis -/
namespace ACSP.Cayley.Double.Corner
open Matrix Entries Module
open scoped Matrix Matrix.Norms.Elementwise LocalAlbert
noncomputable section
attribute [local instance] LocalAlbert.group
variable {O : Type} [NormedEntries O] [NormedSpace ℝ O] [StarRing O]
    [IsScalarTower ℝ O O] [SMulCommClass ℝ O O] [FiniteDimensional ℝ O] [Nontrivial O]
    {d : ℝˣ} {S : ScalarStar ℝ O} (M : Composition ℝ O)
    (dim : finrank ℝ O = 8) (pos : ∀ x : O, x ≠ 0 → 0 < M.norm x)
local notation "J" => space (weights d) S
local notation "G" => automorphisms (weights d) S
local notation "e" => (fun i : Fin 3 => (axisIn i 1 : J))
open Coordinates
local notation "H" => weights d
local notation "L" => columnLength M (weights d)
local notation "P" => projector M (weights d)
local notation "V" => (Fin 3 → O)

variable (d S) (i : Fin 3)
local notation "w₀" => ((weights d) i : ℝ)

def pointAt (g : G) : J := g.val (e 2)
local notation "p₀" => pointAt d S

def coeffAt (g : G) : ℝ := M.re ((p₀ g).val i i)
local notation "a₀" => coeffAt d S M i

def affineColumn (g : G) : V := fun j => (a₀ g)⁻¹ • (p₀ g).val j i
local notation "x₀" => affineColumn d S M i

omit [FiniteDimensional ℝ O] [Nontrivial O] in
theorem point_cont : Continuous p₀ :=
  (continuous_apply _).comp (albert_topology LocalAlbert.induced).continuous

theorem coeff_cont : Continuous a₀ :=
  M.re_continuous.comp ((Entries.off i i : J →ₗ[ℝ] O).continuous_of_finiteDimensional.comp (point_cont d S))

theorem affine_cont {g : G} (h : a₀ g ≠ 0) : ContinuousAt x₀ g := by
  apply continuousAt_pi.mpr
  intro j
  exact ((coeff_cont d S M i).continuousAt.inv₀ h).smul
    ((Entries.off j i : J →ₗ[ℝ] O).continuous_of_finiteDimensional.comp (point_cont d S)).continuousAt

theorem trace_point (g : G) :
    coeffAt d S M 0 g + coeffAt d S M 1 g + coeffAt d S M 2 g = 1 := by
  have q := trace_preserved M g (e 2)
  have rz : M.re 0 = 0 := by simpa using scalar_re M 0
  have ro : M.re 1 = 1 := M.re_unit
  simpa only [coeffAt,pointAt,e_val,single_apply,ite_true,ite_false,rz,ro,zero_add,Fin.reduceEq,not_false_eq_true,
    and_self,false_and,true_and,and_false] using q

omit [FiniteDimensional ℝ O] [Nontrivial O] in
theorem affine_one {g : G} (h : a₀ g ≠ 0) : x₀ g i = 1 := by
  rw [affineColumn,scalar_entry M (p₀ g) i]
  exact inv_smul_smul₀ h _

theorem affine_projector {g : G} (h : a₀ g ≠ 0) : P (x₀ g) = (p₀ g).val := by
  let p := p₀ g
  have pp : p.val * p.val = p.val :=
    congrArg Subtype.val ((g.property (e 2)).symm.trans (congrArg g.val axis_sq))
  obtain ⟨n,hp⟩ := column_chart M p.property pp (scalar_entry M p) (trace_point d S M g) i h
  let y := fun j => p.val j i
  have len : L (x₀ g) = (a₀ g)⁻¹ ^ 2 * L y := by
    unfold columnLength
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [affineColumn,M.norm_smul,mul_left_comm]
  change P y = _ at hp
  change L y ≠ 0 at n
  refine Eq.trans ?_ hp
  ext j k
  rw [projector,projector,Matrix.of_apply,Matrix.of_apply,len,affineColumn,affineColumn,M.scalar,
    smul_mul_assoc,mul_smul_comm,smul_smul,smul_smul]
  change ((H k).val / ((a₀ g)⁻¹ ^ 2 * L y) * (a₀ g)⁻¹ * (a₀ g)⁻¹) • (y j * star (y k)) = _
  congr 1
  field_simp

end
end ACSP.Cayley.Double.Corner
