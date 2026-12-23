import ACSP.SchwartzIntegralLattice

/-! # Reduction of compactly supported functions by extension of scalars -/
namespace ACSP.Weil.LatticeTest
open TensorProduct
noncomputable section
variable {R k X : Type} [CommRing R] [Field k] [TopologicalSpace X] [Algebra R k]

theorem pure (sur : Function.Surjective (algebraMap R k)) (x : k ⊗[R] LatticeTest R X) :
    ∃ f : LatticeTest R X, x = (1 : k) ⊗ₜ[R] f := by
  induction x using TensorProduct.inductionOn with
  | tmul a f =>
    obtain ⟨r,rfl⟩ := sur a
    exact ⟨r • f,by rw [← smul_tmul,Algebra.smul_def,mul_one]⟩
  | add _ _ h j =>
    obtain ⟨f,rfl⟩ := h
    obtain ⟨g,rfl⟩ := j
    exact ⟨f+g,(tmul_add _ _ _).symm⟩

theorem residue_tensor_zero (f : LatticeTest R X) (zero : residueMap R k X f = 0) :
    (1 : k) ⊗ₜ[R] f = 0 := by
  obtain ⟨s,mem,eq⟩ := expand f
  rw [eq,tmul_sum]
  refine Finset.sum_eq_zero fun a ha => ?_
  obtain ⟨x,rfl⟩ := mem a ha
  have e : algebraMap R k (f.val x) = 0 := congrFun (congrArg Subtype.val zero) x
  rw [← smul_tmul,Algebra.smul_def,e,zero_mul,zero_tmul]

def residueEquiv (sur : Function.Surjective (algebraMap R k)) :
    k ⊗[R] LatticeTest R X ≃ₗ[k] Schwartz k X :=
  LinearEquiv.ofBijective ((residueMap R k X).liftBaseChange k) (by
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      intro x h
      obtain ⟨f,rfl⟩ := pure sur x
      rw [LinearMap.liftBaseChange_tmul,one_smul] at h
      exact residue_tensor_zero f h
    · intro y
      obtain ⟨f,rfl⟩ := residue_onto sur y
      exact ⟨1 ⊗ₜ[R] f,by rw [LinearMap.liftBaseChange_tmul,one_smul]⟩)

theorem residueEquiv_one (sur : Function.Surjective (algebraMap R k)) (f : LatticeTest R X) :
    residueEquiv sur ((1 : k) ⊗ₜ[R] f) = residueMap R k X f :=
  (LinearMap.liftBaseChange_tmul k (residueMap R k X) 1 f).trans (one_smul _ _)

end
end ACSP.Weil.LatticeTest
