import ACSP.CoverEulerOne
import ACSP.PowerKernelGroup
import ACSP.ThetaCechDegrees

/-! # Riemann–Roch in the form needed for the polarization kernel

The degree in Riemann–Roch is a scheme length. The Euler
characteristic is computed with signs before squaring.
-/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj LocalFrameMap Index Matrix
open ACSP.TwoLines.FiniteKernel
noncomputable section
variable {k : Type} [Field k] {T Z Y : Over (Spec (CommRingCat.of k))}
    {I Pic R : Type} [Fintype I] [DecidableEq I] [AddCommGroup Pic]
    [Ring R] {incl : Matrix I I ℤ →+* R}
    {D : PowerRR incl Pic} {U : Pic → T.left.Modules}
    (M : MumfordCover T Z D U)

/-- Length of the scheme kernel of a map of abelian varieties, relative to
an affine presentation over the ground field. -/
def kernelLength [GrpObj Y] (g : Z ⟶ Y) (d : ℤ) : Prop :=
  let K := equalizer g (1 : Z ⟶ Y)
  IsFinite K.hom ∧ ∀ (S : Type) [CommRing S] [Algebra k S] [FiniteDimensional k S],
    Nonempty (base k S ≅ K) → d = (Module.finrank k S : ℤ)

variable [CharP k 2]

def MumfordCover.comparison {o : Z.left} {s : Z.left ⟶ Z.left}
    (cover : Atlas Z.left s o) : Prop :=
  ∀ N : Z.left.Modules, locallyFreeOne N → affineAcyclic N →
    FiniteDimensional k (firstCohomology Z.hom cover N) ∧
    Module.finrank k (firstCohomology Z.hom cover N) = M.h N 1

open ACSP.Arithmetic.HamiltonSplit OddCohomology
variable [GrpObj Z] [IsCommMonObj Z] [GrpObj Y] (φ : Z ⟶ Y) [IsMonHom φ]
    {L : Z.left.Modules} (G : CechData Z L)

theorem MumfordCover.ranks (comparison : M.comparison G.cover)
    (index : ∀ j, M.euler (bundle L j) = -(M.h (bundle L j) 1 : ℤ))
    (length : ∀ j : OddIndex, kernelLength (φ^(j.n^2)) ((M.euler (bundle L j))^2)) :
    FinitePolarizationRanks φ G := by
  intro j
  obtain ⟨fin,dim⟩ := comparison (bundle L j) (free_bundle L G.line j) (G.affine j)
  obtain ⟨finite,rr⟩ := length j
  let _ := PowerKernel.group φ (j.n^2)
  refine ⟨fin,equalizer (φ^(j.n^2)) (1 : Z ⟶ Y),inferInstance,equalizer.ι _ _,
    inferInstance,PowerKernel.inclusion_hom φ (j.n^2),finite,PowerKernel.killed φ (j.n^2),?_⟩
  intro S _ _ _ e
  have h := rr S e
  rw [index,neg_sq,← dim] at h
  exact_mod_cast h

end
end ACSP.Inversion.ProjectivePair.Cech
