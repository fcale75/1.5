import ACSP.AdmissibleDensity

/-! # Evaluation on the multiplicity space of an admissible local factor -/
namespace ACSP.ClassSet
open Filter Topology Weil Detection Picard Module
open scoped TensorProduct MonoidAlgebra
noncomputable section
variable {A G K X E : Type} [Group A] [Group G] [Field K]
    [AddCommGroup X] [Module K X] [AddCommGroup E] [Module K E]
    (v : Factor G A) (π : A →* X ≃ₗ[K] X) (τ : G →* E ≃ₗ[K] E)

variable [IsAlgClosed K] [Nontrivial E]
    (irr : ∀ U, Stable τ U → U ≠ ⊥ → U = ⊤)
    {U : Subgroup G} [FiniteDimensional K (fixedSpace τ U)]
    (witness : ∃ x ∈ fixedSpace τ U, x ≠ 0)

include irr witness in
theorem admissible_evaluation : Function.Injective (localEval v π τ) := by
  classical
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨s,rfl⟩ := TensorProduct.exists_finset z
  let t := s.image Prod.snd
  let W := Submodule.span K (t : Set E)
  have : FiniteDimensional K W := FiniteDimensional.span_of_finite K t.finite_toSet
  let b := finBasis K W
  choose l hl using fun i => (b.coord i).exists_extend
  have exp (y : E) (hy : y ∈ t) :
      ∑ i, l i y • (b i).val = y := by
    let w : W := ⟨y,Submodule.subset_span hy⟩
    have ev (i) : l i y = (b.repr w) i := DFunLike.congr_fun (hl i) w
    simp_rw [ev]
    exact (map_sum W.subtype (fun i => (b.repr w) i • b i) Finset.univ).symm.trans
      (congrArg W.subtype (b.sum_repr w))
  rw [map_sum] at hz
  have coeff (i) : ∑ p ∈ s, l i p.2 • p.1 = 0 := by
    apply Subtype.ext
    apply LinearMap.ext
    intro y
    obtain ⟨d,hd⟩ := local_density v π τ irr witness ((l i).smulRight y) t
    have eq := congrArg d hz
    rw [map_sum,map_zero] at eq
    change (localMaps v π τ).subtype (∑ p ∈ s, l i p.2 • p.1) y = 0
    rw [map_sum,LinearMap.sum_apply]
    refine Eq.trans (Finset.sum_congr rfl ?_) eq
    intro p hp
    change (l i p.2) • p.1.val y = d (p.1.val p.2)
    rw [← hd p.1 p.2 (Finset.mem_image_of_mem _ hp),LinearMap.smulRight_apply,map_smul]
  calc
    _ = ∑ p ∈ s, ∑ i, (l i p.2 • p.1) ⊗ₜ[K] (b i).val := by
      apply Finset.sum_congr rfl
      intro p hp
      simp_rw [TensorProduct.smul_tmul]
      rw [← TensorProduct.tmul_sum,exp _ (Finset.mem_image_of_mem _ hp)]
    _ = 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro i _
      rw [← TensorProduct.sum_tmul,coeff,TensorProduct.zero_tmul]

def admissible_tensor (simple : ∀ V, Stable τ V → V ≠ ⊥ → V = ⊤)
    (w : ∃ x ∈ fixedSpace τ U, x ≠ 0) (cover : copies v π τ = ⊤) :
    (localMaps v π τ) ⊗[K] E ≃ₗ[K] X :=
  LinearEquiv.ofBijective (localEval v π τ)
    ⟨admissible_evaluation v π τ simple w,localEval_onto v π τ cover⟩

end
end ACSP.ClassSet
