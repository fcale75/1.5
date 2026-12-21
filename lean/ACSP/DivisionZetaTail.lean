import ACSP.DivisionZetaShells

/-! # A Schwartz function is invariant under units off finitely many shells -/
namespace ACSP.OddDivision
open MeasureTheory NumberField IsDedekindDomain HeightOneSpectrum Hermitian Hermitian.QuaternionModel
open WithZero IsLocalRing
open scoped Pointwise NNReal ENNReal
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
noncomputable section
variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
    {A : Type} [NormedDivisionRing A] [StarRing A] [Algebra (v.adicCompletion F) A]
    (C : QuaternionModel (v.adicCompletion F) A)
local notation "Kᵥ" => v.adicCompletion F
local notation "Oᵥ" => v.adicCompletionIntegers F
local notation "kᵥ" => ResidueField (v.adicCompletionIntegers F)
local notation "qv" => v.asIdeal.absNorm

open ClassSet Picard Weil Filter Topology
variable [IsUltrametricDist A] [ProperSpace A]
    (norm : ∀ x, ‖x‖ = C.absolute x)


include norm in
omit [ProperSpace A] in
theorem principal_shell (u : Aˣ) (hu : u ∈ principalSubgroup A) (g : Aˣ) (n : ℤ) :
    u*g ∈ zetaShell C n ↔ g ∈ zetaShell C n := by
  have e := (normIndex_eq C norm (u*g) g).mpr (by
    rw [Units.val_mul,norm_mul,small_unit (x := u.val) hu,one_mul])
  simp only [zetaShell,Set.mem_ofPred_eq,e]

include norm in
omit [ProperSpace A] in
theorem exceptional_shells {f : A → ℂ} (lc : IsLocallyConstant f) (cp : HasCompactSupport f) :
    ∃ J : Set ℤ, J.Finite ∧ ∀ n ∉ J, ∀ g ∈ zetaShell C n,
      ∀ u ∈ principalSubgroup A, f (u*g).val = f g.val := by
  obtain ⟨δ,pos,near⟩ := Metric.isOpen_iff.mp (lc.isOpen_fiber (f 0)) 0 rfl
  let S := tsupport f \ Metric.ball 0 δ
  let U := (Units.val : Aˣ → A) ⁻¹' S
  have compact : IsCompact U := by
    rw [Units.isEmbedding_val₀.isCompact_iff,Set.image_preimage_eq_of_subset]
    · exact cp.isCompact.diff Metric.isOpen_ball
    intro x hx
    refine ⟨Units.mk0 x ?_,rfl⟩
    rintro rfl
    exact hx.2 (Metric.mem_ball_self pos)
  let _ : CompactSpace U := isCompact_iff_compactSpace.mp compact
  have fin := ((index_lc C norm).comp_continuous
    (continuous_subtype_val : Continuous (fun g : U => g.val))).range_finite
  refine ⟨_,fin,?_⟩
  intro n out g hg u hu
  have eq : ‖(u*g).val‖ = ‖g.val‖ := by
    rw [Units.val_mul,norm_mul,small_unit (x := u.val) hu,one_mul]
  by_cases h : ‖g.val‖ < δ
  · have m (y : Aˣ) (e : ‖y.val‖ = ‖g.val‖) : f y.val = f 0 :=
      near (by rw [Metric.mem_ball,dist_zero_right,e]; exact h)
    exact (m (u*g) eq).trans (m g rfl).symm
  have zero (y : Aˣ) (hy : y ∈ zetaShell C n) (e : ‖y.val‖ = ‖g.val‖) : f y.val = 0 := by
    by_contra nz
    have mem : y ∈ U := ⟨subset_tsupport f nz,by rw [Metric.mem_ball,dist_zero_right,e]; exact h⟩
    exact out ⟨⟨y,mem⟩,hy⟩
  exact (zero (u*g) ((principal_shell C norm u hu g n).mpr hg) eq).trans (zero g hg rfl).symm

end
end ACSP.OddDivision
