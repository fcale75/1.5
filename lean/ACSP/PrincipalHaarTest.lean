import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.MetricSpace.Ultra.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Analysis.Normed.Field.Basic

/-! # Mean-zero tests detecting variation on principal units -/
namespace ACSP.OddDivision
open MeasureTheory Metric Filter Topology IsUltrametricDist
open scoped Classical
noncomputable section
variable {A : Type} [NormedDivisionRing A] [IsUltrametricDist A] [ProperSpace A]
    [MeasurableSpace A] [BorelSpace A] (μ : Measure A) [μ.IsAddHaarMeasure]

/-- A compactly supported, locally constant function supported in the
first principal units and of additive integral zero. -/
def principalTest (f : A → ℂ) : Prop :=
  IsLocallyConstant f ∧ HasCompactSupport f ∧
  Function.support f ⊆ ball 1 1 ∧ (∫ x, f x ∂μ) = 0

theorem normalized_ball {b : A → ℂ} (lc : IsLocallyConstant (fun u : Aˣ => b u.val))
    (u : Aˣ) (hu : u.val ∈ ball (1:A) 1) :
    ∃ f : A → ℂ, IsLocallyConstant f ∧ HasCompactSupport f ∧
      Function.support f ⊆ ball 1 1 ∧ Integrable f μ ∧ (∫ x, f x ∂μ) = 1 ∧
      Integrable (fun x => f x * b x) μ ∧ (∫ x, f x * b x ∂μ) = b u.val := by
  obtain ⟨U,op,e⟩ := Units.isEmbedding_val₀.isInducing.isOpen_iff.mp (lc.isOpen_fiber (b u.val))
  have mem : u.val ∈ U := show u ∈ Units.val ⁻¹' U from e.symm ▸ (show b u.val = b u.val from rfl)
  obtain ⟨r,pos,le⟩ := Metric.isOpen_iff.mp (op.inter isOpen_ball) _ ⟨mem,hu⟩
  let S := ball u.val r
  have cl : IsClopen S := isClopen_ball _ _
  have cp : IsCompact S := (isCompact_closedBall _ _).of_isClosed_subset cl.1 ball_subset_closedBall
  have nz : (μ.real S : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (ENNReal.toReal_pos (cl.2.measure_pos μ ⟨u.val,mem_ball_self pos⟩).ne'
      cp.measure_lt_top.ne).ne'
  let c := (μ.real S : ℂ)⁻¹
  let f := S.indicator (fun _ => c)
  have lc' : IsLocallyConstant f := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    by_cases h : x ∈ S
    · filter_upwards [cl.2.mem_nhds h] with y hy
      simp [f,h,hy]
    filter_upwards [cl.1.isOpen_compl.mem_nhds h] with y hy
    simp [f,h,show y ∉ S from hy]
  have sub : Function.support f ⊆ S := by
    intro x hx
    exact of_not_not fun h => hx (Set.indicator_of_notMem h _)
  have int : Integrable f μ := (integrable_indicator_iff cl.2.measurableSet).mpr
    (integrableOn_const cp.measure_lt_top.ne)
  have mass : (∫ x, f x ∂μ) = 1 := by
    rw [integral_indicator_const c cl.2.measurableSet,Complex.real_smul]
    exact mul_inv_cancel₀ nz
  have eq : (fun x => f x * b x) = fun x => f x * b u.val := by
    funext x
    by_cases h : x ∈ S
    · have nx : x ≠ 0 := by
        intro hx
        have z := (le h).2
        simp [hx,mem_ball] at z
      have a : Units.mk0 x nx ∈ Units.val ⁻¹' U := (le h).1
      rw [e] at a
      rw [show b x = b u.val from a]
    simp [f,h]
  refine ⟨f,lc',HasCompactSupport.of_support_subset_isCompact cp sub,
    fun x hx => (le (sub hx)).2,int,mass,?_⟩
  rw [eq,integral_mul_const,mass,one_mul]
  exact ⟨int.mul_const _,rfl⟩

theorem test_difference {b : A → ℂ} (lc : IsLocallyConstant (fun u : Aˣ => b u.val))
    (u : Aˣ) (hu : ‖u.val-1‖ < 1) :
    ∃ f : A → ℂ, principalTest μ f ∧ (∫ x, f x * b x ∂μ) = b u.val - b 1 := by
  obtain ⟨f,lf,cf,sf,hf,mf,if',ef⟩ := normalized_ball μ lc u (by rwa [mem_ball,dist_eq_norm])
  obtain ⟨g,lg,cg,sg,hg,mg,ig,eg⟩ := normalized_ball μ lc 1 (by simp)
  refine ⟨f-g,⟨lf.sub lg,cf.sub cg,?_,?_⟩,?_⟩
  · intro x hx
    by_contra h
    have a : f x = 0 := Classical.byContradiction fun ne => h (sf ne)
    have b' : g x = 0 := Classical.byContradiction fun ne => h (sg ne)
    exact hx (by rw [Pi.sub_apply,a,b',sub_zero])
  · simp only [Pi.sub_apply,integral_sub hf hg,mf,mg,sub_self]
  simp only [Pi.sub_apply,sub_mul,integral_sub if' ig,ef,eg,Units.val_one]

end
end ACSP.OddDivision
