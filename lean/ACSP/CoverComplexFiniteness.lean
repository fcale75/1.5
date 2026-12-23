import ACSP.CoverComplexCokernel
import ACSP.CoverComplexFirst
import ACSP.CechAcyclicCover

namespace ACSP.Polarization.Finiteness.CoverComplex
open AlgebraicGeometry CategoryTheory TopologicalSpace
open Inversion.ProjectivePair.Cech
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
variable {k : Type} [Field k] {X : Scheme.{0}} {ι : Type} [DecidableEq ι]
    (p : X ⟶ Spec (CommRingCat.of k)) (W : ι → X.Opens) {M N : X.Modules}

open CategoryTheory.Limits

variable [Fintype ι] [CharP k 2] [IsAffineHom (pullback.diagonal (terminal.from X))]

theorem sheaf_finite (cov : LineAtlas.Covers W) (aff : ∀ i, IsAffineOpen (W i))
    (n : ℕ) (acyclic : affineAcyclic M) (small : finite p W M n) :
    Module.Finite k (sheafGroup p M n) := by
  induction n generalizing M with
  | zero =>
    have := finite_global p W M small cov
    exact Module.Finite.of_surjective (FirstPull.sectionsEquiv p M).toLinearMap
      (FirstPull.sectionsEquiv p M).surjective
  | succ n ih =>
    let S := ShortComplex.mk _ _ (cokernel.condition (Injective.ι M))
    have e : S.ShortExact := {
      exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel (Injective.ι M)) }
    have : TopCat.Presheaf.IsFlasque S.X₂.presheaf := injective_module_flasque (Injective.under M)
    cases n with
    | zero =>
      exact finite_one p e (finite_coker p W e cov aff acyclic small)
    | succ n =>
      have := ih (quotient_affine e acyclic) (finite_next p W e aff acyclic n small)
      exact Module.Finite.of_surjective (Snapper.connecting p e (n+1)) (onto p e (n+1))

end
end ACSP.Polarization.Finiteness.CoverComplex
