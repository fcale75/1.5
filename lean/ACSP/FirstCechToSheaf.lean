import ACSP.SectionToSheaf
import ACSP.CechEulerRank

/-! # Comparison of Čech and sheaf cohomology in degree one

Choose the first step of an injective resolution of N. For both
cohomology groups the same quotient of global sections computes H¹.
The comparison is linear over the ground field.
-/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits LocalFrameMap Index Matrix
noncomputable section
variable {k : Type} [Field k] [CharP k 2]
    {X : Scheme.{0}} {o : X} {s : X ⟶ X}
    (p : X ⟶ Spec (CommRingCat.of k)) (D : Atlas X s o) (N : X.Modules)

set_option maxHeartbeats 1200000

def firstCechToSheaf (van : affineAcyclic N) :
    firstCohomology p D N ≃ₗ[k] sheafFirst p N := by
  let S := resolutionOne N
  have ex : S.ShortExact := resolutionOne_exact N
  have := ex.mono_f
  have : TopCat.Presheaf.IsFlasque S.X₂.presheaf := injective_module_flasque (Injective.under N)
  have bij : Function.Bijective (sectionComparison p D S) := by
    refine ⟨sectionComparison_injective _ _ _ ex.exact,sectionComparison_onto _ _ _ ex.exact ?_⟩
    intro J
    obtain ⟨i,hi⟩ := Finset.card_eq_one.mp J.property.2
    have h : region D J.val = D.U i := by
      rw [hi]
      apply le_antisymm (iInf_le (fun j : ({i} : Finset X) => D.U j.val) ⟨i,by simp⟩)
      refine le_iInf fun j => ?_
      rw [Finset.mem_singleton.mp j.property]
    exact onto_affine ex van _ (h.symm ▸ D.affine i)
  exact (LinearEquiv.ofBijective _ bij).trans (sectionToSheaf p ex)

def forgetFirst : sheafFirst p N ≃ sheafCohomology N 1 := Equiv.refl _

variable {T Z : Over (Spec (CommRingCat.of k))}
    {I Pic R : Type} [Fintype I] [DecidableEq I] [AddCommGroup Pic]
    [Ring R] {incl : Matrix I I ℤ →+* R}
    {rr : PowerRR incl Pic} {U : Pic → T.left.Modules}
    (M : MumfordCover T Z rr U)

/-- Coherent finiteness and the meaning of the numerical h¹ in the index data.
These assertions concern the actual sheaf cohomology and involve no cover. -/
def MumfordCover.firstDimension : Prop :=
  ∀ L : Z.left.Modules, locallyFreeOne L →
    FiniteDimensional k (sheafFirst Z.hom L) ∧
    Module.finrank k (sheafFirst Z.hom L) = M.h L 1

theorem MumfordCover.firstDimension.compare {M : MumfordCover T Z rr U}
    (h : M.firstDimension) {y : Z.left} {t : Z.left ⟶ Z.left} (E : Atlas Z.left t y) :
    M.comparison E := by
  intro L line ac
  obtain ⟨fin,dim⟩ := h L line
  let v := firstCechToSheaf Z.hom E L ac
  exact ⟨FiniteDimensional.of_injective v.toLinearMap v.injective,v.finrank_eq.trans dim⟩

end
end ACSP.Inversion.ProjectivePair.Cech
