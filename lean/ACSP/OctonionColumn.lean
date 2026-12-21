import ACSP.OctonionPerturbation

/-! # Choosing two entries freely near any column -/
namespace ACSP.Cayley.Composition
open Module Double Filter Topology
noncomputable section
variable {K O : Type} [NontriviallyNormedField K] [CompleteSpace K] [CharZero K]
    [NormedEntries O] [NormedSpace K O] [StarRing O] [IsScalarTower K O O]
    [SMulCommClass K O O] [FiniteDimensional K O] [Nontrivial O] (M : Composition K O)
local notation "q" => M.polarPure

variable (dim : finrank K O = 8) (nd : M.Nondegenerate)


omit [CompleteSpace K] in
include dim nd in
theorem perturb_column {x : Fin 3 → O} {i j k : Fin 3} (ji : j ≠ i) (ki : k ≠ i)
    (kj : k ≠ j) {p : (Fin 3 → O) → Prop} (h : ∀ᶠ y in 𝓝 x, p y) :
    ∃ y, p y ∧ y i = x i ∧ M.norm (M.pure (y j)) ≠ 0 ∧ M.pureGram (y j) (y k) ≠ 0 := by
  have near (u : Fin 3 → O) (l : Fin 3) :
      Tendsto (Function.update u l) (𝓝 (u l)) (𝓝 u) := by
    have c : Continuous (Function.update u l) := by
      apply continuous_pi
      intro r
      by_cases hr : r = l
      · simp [hr]; exact continuous_id
      simp [hr]; exact continuous_const
    simpa using c.tendsto (u l)
  obtain ⟨b,hb,nb⟩ := perturb_quadratic (fun z => q z z) (M.nonzero_pure_norm dim nd)
    M.polar_parallelogram ((near x j).eventually (eventually_eventually_nhds.mpr h))
  rw [M.polar_self] at nb
  have nz : M.pure b ≠ 0 := by
    intro z
    apply nb
    rw [z]
    simpa using M.norm_smul (0:K) (0:O)
  obtain ⟨c,hc,gc⟩ := perturb_quadratic (M.pureGram b) (M.nonzero_gram dim nd nz)
    (M.gram_parallelogram b) ((near (Function.update x j b) k).eventually hb)
  exact ⟨_,hc,by simp [ki.symm,ji.symm],by simpa [kj.symm] using nb,by simpa [kj.symm] using gc⟩

theorem pair_gram_continuous {X : Type} [TopologicalSpace X] {a b : X → O}
    (ca : Continuous a) (cb : Continuous b) :
    Continuous (fun x => M.pureGram (a x) (b x)) :=
  by
    have c : Continuous (fun y => q y y) := by
      simp_rw [M.polar_self]
      exact M.norm_continuous.comp M.imaginary.continuous_of_finiteDimensional
    let m : O →L[K] O →L[K] K :=
      LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp q)
    have r : Continuous (fun x => q (a x) (b x)) :=
      (m.continuous.comp ca).clm_apply cb
    exact ((c.comp ca).mul (c.comp cb)).sub (r.pow 2)

end
end ACSP.Cayley.Composition

