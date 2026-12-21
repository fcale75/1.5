import ACSP.LineProjection
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Small isometries with two prescribed directions

The two entries of g E₁₁ g⁻¹ move in exactly the chosen directions.
At this stage g belongs to a single fixed local quaternionic group.
-/
namespace ACSP.Cayley.Double
open Matrix Hermitian Filter Topology
open scoped Matrix
noncomputable section
variable {F D : Type} [NontriviallyNormedField F] [CharZero F] [CompleteSpace F]
    [Ring D] [StarRing D] [Algebra F D] [TopologicalSpace D] [IsTopologicalRing D]
    [ContinuousSMul F D] [ContinuousStar D] [T2Space D] [FiniteDimensional F D]
    (B : QuaternionModel F D) (d : Fˣ) (u v : D)
local notation "H" => gram (D := D) (d : F)

omit [CharZero F] [CompleteSpace F] [IsTopologicalRing D] [ContinuousStar D]
  [T2Space D] [FiniteDimensional F D] [StarRing D] in
theorem continuous_ray : Continuous (fun t : F => ray u v t) := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_const
  · exact continuous_id.smul continuous_const
  · exact continuous_id.smul continuous_const

omit [CharZero F] in
theorem length_limit : Tendsto (fun t : F => length B d (ray u v t)) (𝓝 0) (𝓝 1) := by
  have c : Continuous (fun t : F => length B d (ray u v t)) :=
    (real B).continuous_of_finiteDimensional.comp
      ((continuous_ray u v).star.dotProduct (continuous_const.matrix_mulVec (continuous_ray u v)))
  simpa only [length_zero] using c.tendsto 0

omit [CharZero F] in
theorem projection_limit : Tendsto (fun t : F => project B d (ray u v t)) (𝓝 0)
    (𝓝 (first D)) := by
  have hn : ContinuousAt (fun t : F => length B d (ray u v t)) 0 := by
    simpa only [ContinuousAt,length_zero] using length_limit B d u v
  have w := continuous_ray (F := F) u v
  have rc : Continuous (fun t : F => rankOne H (ray u v t)) :=
    (w.matrix_vecMulVec w.star).mul continuous_const
  have c : ContinuousAt (fun t : F => project B d (ray u v t)) 0 :=
    (hn.inv₀ (length_zero B u v ▸ one_ne_zero)).smul rc.continuousAt
  simpa only [project_zero] using c.tendsto

include B in
theorem nearby_lines {W : Set (Mat D)} (hw : W ∈ 𝓝 1) :
    ∃ g : isometries H, g.val.val ∈ W ∧
      ∃ c : F, c ≠ 0 ∧ conjugate g.val (first D) 1 0 = c • u ∧
        conjugate g.val (first D) 0 2 = (c*(d:F)) • star v := by
  let f := fun t : F => length B d (ray u v t)
  let A := fun t : F => symm (project B d (ray u v t)) * symm (first D)
  have a : Tendsto A (𝓝 0) (𝓝 1) := by
    have q := projection_limit B d u v
    have s : Tendsto (fun t : F => symm (project B d (ray u v t))) (𝓝 0) (𝓝 (symm (first D))) :=
      (q.add q).sub tendsto_const_nhds
    have e := s.mul (tendsto_const_nhds (x := symm (first D)))
    simpa only [symm_sq first_sq] using e
  have b : Tendsto f (𝓝 0) (𝓝 1) := length_limit B d u v
  have c : Tendsto (fun t => 2 * (f t)⁻¹ - 1) (𝓝 0) (𝓝 1) := by
    have i := b.inv₀ one_ne_zero
    simpa only [inv_one,mul_one,show (2:F) - 1 = 1 by ring] using
      (i.const_mul 2).sub (tendsto_const_nhds (x := (1:F)))
  have n : ∀ᶠ t in 𝓝[≠] (0:F), A t ∈ W ∧ f t ≠ 0 ∧ 2 * (f t)⁻¹ - 1 ≠ 0 :=
    (Filter.Eventually.and (show ∀ᶠ t in 𝓝 (0:F), A t ∈ W from a hw)
      ((b.eventually (eventually_ne_nhds one_ne_zero)).and
        (c.eventually (eventually_ne_nhds one_ne_zero)))).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,⟨ht,hf,hn⟩,nt⟩ := (n.and self_mem_nhdsWithin).exists
  exact ⟨along B hf,ht,2 * (f t)⁻¹ * t * (2 * (f t)⁻¹ - 1),
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (inv_ne_zero hf)) nt) hn,
    along_entries B hf⟩

end
end ACSP.Cayley.Double
