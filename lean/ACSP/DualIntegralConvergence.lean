import ACSP.DivisionDualIntegral
import ACSP.CompactFourierShell

/-! # Absolute convergence of the dual integral on principal tests -/
namespace ACSP.OddDivision
open MeasureTheory NumberField IsDedekindDomain HeightOneSpectrum Hermitian Hermitian.QuaternionModel
open WithZero
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
noncomputable section
variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
    {A : Type} [NormedDivisionRing A] [StarRing A] [Algebra (v.adicCompletion F) A]
    (C : QuaternionModel (v.adicCompletion F) A)
local notation "Kᵥ" => v.adicCompletion F
local notation "Oᵥ" => v.adicCompletionIntegers F
variable [MeasurableSpace A] [BorelSpace A] (μ : Measure A)
    (norm : ∀ x, ‖x‖ = C.absolute x)
    {ψ : v.adicCompletion F →+ Additive ℂˣ} {f b : A → ℂ}

open Filter Topology
variable [IsUltrametricDist A]

include norm in
omit [BorelSpace A] in
theorem traceFourier_lc (triv : ∀ z ∈ Oᵥ, ψ z = 0) (test : principalTest μ f) :
    IsLocallyConstant (traceFourier C μ ψ f) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro y
  filter_upwards [Metric.ball_mem_nhds y zero_lt_one] with z hz
  rw [Metric.mem_ball,dist_eq_norm] at hz
  unfold traceFourier
  congr 1
  funext x
  by_cases h : f x = 0
  · rw [h,zero_mul,zero_mul]
  have sm := test.2.2.1 (show x ∈ Function.support f from h)
  rw [Metric.mem_ball,dist_eq_norm] at sm
  have near : ‖x-1‖ < ‖(1:A)‖ := by rwa [norm_one]
  have unit := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm near.ne
  rw [sub_add_cancel,max_eq_right near.le,norm_one] at unit
  let u := Units.mk0 x (norm_pos_iff.mp (by rw [unit]; exact zero_lt_one))
  have hu : localUnit C u := by
    unfold localUnit
    rw [← Valued.toNormedField.norm_eq_one_iff,← Real.sq_sqrt (norm_nonneg _),
      ← absolute,← norm,show ‖u.val‖ = 1 from unit,one_pow]
  exact congrArg (f x * ·) (nearby_phase C norm ψ triv u hu z y hz)

include norm in
omit [BorelSpace A] in
theorem dualIntegrand_lc (triv : ∀ z ∈ Oᵥ, ψ z = 0) (test : principalTest μ f)
    (lc : IsLocallyConstant (fun u : Aˣ => b u.val)) (X : ℂ) :
    IsLocallyConstant (dualIntegrand C μ ψ f b X) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro y
  have hy := (traceFourier_lc C μ norm triv test).eventually_eq y
  by_cases n : traceFourier C μ ψ f y = 0
  · filter_upwards [hy] with z hz
    simp only [dualIntegrand,hz,n,zero_mul]
  have nz : y ≠ 0 := by
    intro eq
    apply n
    apply traceFourier_below C μ norm triv test
    rintro mem
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp mem
    change Valued.v (C.nrd y) = exp (j : ℤ) at hj
    rw [eq,show C.nrd 0 = 0 by simp [nrd],map_zero] at hj
    exact exp_ne_zero hj.symm
  let u := Units.mk0 y nz
  have lb : IsLocallyConstant (fun w : Aˣ => b w.val⁻¹) := by
    simpa only [Function.comp_def,Units.val_inv_eq_inv_val] using lc.comp_continuous
      (continuous_inv : Continuous (fun w : Aˣ => w⁻¹))
  obtain ⟨U,op,e⟩ := Units.isEmbedding_val₀.isInducing.isOpen_iff.mp (lb.isOpen_fiber (b y⁻¹))
  have mem : y ∈ U := show u ∈ Units.val ⁻¹' U from e.symm ▸ (show b u.val⁻¹ = b y⁻¹ from rfl)
  filter_upwards [hy,op.mem_nhds mem,Metric.ball_mem_nhds y (norm_pos_iff.mpr nz)] with z hz hU ht
  rw [Metric.mem_ball,dist_eq_norm] at ht
  have eq := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm ht.ne
  rw [sub_add_cancel,max_eq_right ht.le] at eq
  have val : Valued.v (C.nrd z) = Valued.v (C.nrd y) := by
    apply le_antisymm <;> rw [← not_lt,reduced_lt C norm,eq] <;> exact lt_irrefl _
  have a : Units.mk0 z (norm_pos_iff.mp (eq.symm ▸ norm_pos_iff.mpr nz)) ∈ Units.val ⁻¹' U := hU
  rw [e] at a
  simp only [dualIntegrand,hz,val,show b z⁻¹ = b y⁻¹ from a]

include norm in
omit [MeasurableSpace A] [BorelSpace A] [IsUltrametricDist A] in
theorem compact_shell [ProperSpace A] (j : ℕ) : IsCompact (shell C j) := by
  rcases (shell C j).eq_empty_or_nonempty with h | ⟨x,hx⟩
  · rw [h]; exact isCompact_empty
  have eq : shell C j = Metric.sphere (0:A) ‖x‖ := by
    ext y
    rw [Metric.mem_sphere,dist_zero_right]
    change Valued.v (C.nrd y) = exp (j : ℤ) ↔ ‖y‖ = ‖x‖
    rw [← (show Valued.v (C.nrd x) = exp (j : ℤ) from hx)]
    simp only [le_antisymm_iff, ← not_lt, reduced_lt C norm]
  rw [eq]
  exact isCompact_sphere _ _

include norm in
theorem dualIntegrand_integrable [ProperSpace A] [μ.IsAddHaarMeasure]
    (triv : ∀ z ∈ Oᵥ, ψ z = 0) (nt : ∃ z, traceCharacter C ψ z ≠ 0)
    (test : principalTest μ f) (lc : IsLocallyConstant (fun u : Aˣ => b u.val)) (X : ℂ) :
    Integrable (dualIntegrand C μ ψ f b X) μ := by
  obtain ⟨N,high⟩ := traceFourier_high C μ norm nt test
  have cp : IsCompact (⋃ j ∈ Finset.range N, shell C j) :=
    (Finset.range N).finite_toSet.isCompact_biUnion (fun j _ => compact_shell C norm j)
  apply (dualIntegrand_lc C μ norm triv test lc X).continuous.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact cp
  intro y hy
  have nz : traceFourier C μ ψ f y ≠ 0 := by
    intro eq
    exact hy (by rw [dualIntegrand,eq,zero_mul,zero_mul])
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (of_not_not (mt (traceFourier_below C μ norm triv test y) nz))
  have small : j < N := lt_of_not_ge fun h => nz (high j h ⟨y,hj⟩)
  exact Set.mem_iUnion₂.mpr ⟨j,Finset.mem_range.mpr small,hj⟩

end
end ACSP.OddDivision
