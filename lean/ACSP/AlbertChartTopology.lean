import ACSP.AlbertChartAction
import ACSP.AlbertNormTopology

/-! # Continuity of the symmetry in column coordinates -/
namespace ACSP.Cayley.Double
open Module Matrix Coordinates Topology Filter
open scoped Matrix.Norms.Elementwise
noncomputable section
variable {K O : Type} [NontriviallyNormedField K] [CompleteSpace K] [CharZero K]
    [NormedEntries O] [NormedSpace K O] [StarRing O] [IsScalarTower K O O]
    [SMulCommClass K O O] [FiniteDimensional K O] [Nontrivial O] (N : Composition K O)
    (h : Fin 3 → Kˣ)

omit [IsScalarTower K O O] [SMulCommClass K O O] in
theorem realAt_cont (i : Fin 3) : Continuous (realAt N i) := by
  apply continuous_pi
  intro j
  by_cases e : j = i
  · simp only [realAt,e,ite_true]
    exact (N.re_continuous.comp (continuous_apply i)).smul continuous_const
  simp only [realAt,e,ite_false]
  exact continuous_apply _

theorem length_cont : Continuous (columnLength N h) :=
  continuous_finsetSum _ fun j _ => continuous_const.mul (N.norm_continuous.comp (continuous_apply j))

omit [StarRing O] [Nontrivial O] [CharZero K] in
include K in
theorem chart_mul : ContinuousMul O := by
  let m : O →ₗ[K] O →ₗ[K] O := LinearMap.mk₂ K (fun x y : O => x * y)
    add_mul smul_mul_assoc mul_add (by intro a x b; rw [mul_smul_comm])
  exact ⟨((continuousBilinear m).continuous.comp continuous_fst).clm_apply continuous_snd⟩

theorem projector_cont {x : Fin 3 → O} (ne : columnLength N h x ≠ 0) :
    ContinuousAt (projector N h) x := by
  have : ContinuousMul O := chart_mul (K := K)
  let c : O →ₗ[K] O := ⟨⟨star,star_add⟩,N.scalar⟩
  have sc : Continuous (star : O → O) := c.continuous_of_finiteDimensional
  apply continuousAt_pi.mpr
  intro j
  apply continuousAt_pi.mpr
  intro k
  exact (continuousAt_const.div (length_cont N h).continuousAt ne).smul
    ((continuous_apply j).continuousAt.mul (sc.comp (continuous_apply k)).continuousAt)

theorem symmetry_cont {x : Fin 3 → O} (ne : columnLength N h x ≠ 0) (z : Mat O) :
    ContinuousAt (fun y => symmetry (projector N h y) z) x := by
  have : ContinuousMul O := chart_mul (K := K)
  have m := projector_cont N h ne
  have r {f : (Fin 3 → O) → Mat O} (hf : ContinuousAt f x) :
      ContinuousAt (fun y => peirce (projector N h y) (f y)) x :=
    ((m.mul hf).add (hf.mul m)).sub hf
  exact ((r (r continuousAt_const)).add (r (r continuousAt_const))).sub continuousAt_const

end
end ACSP.Cayley.Double
