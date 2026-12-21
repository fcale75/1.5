import ACSP.HamiltonCechLevels
import ACSP.OddInitialCohomology
import ACSP.PrimeFactorSections
import ACSP.HamiltonKernelRanks

/-! # The initial subspace and the dimension input in the Tate tower -/
namespace ACSP.Arithmetic.HamiltonSplit
open AlgebraicGeometry CategoryTheory Inversion Inversion.ProjectivePair
open Inversion.ProjectivePair.Cech Inversion.ProjectivePair.Cech.OddCohomology
open NumberField
noncomputable section
open scoped Classical


variable {F I J k X₀ : Type} [Field F] [NumberField F] [Fintype I] [Field k] [CharP k 2]
    [AddCommGroup X₀] {W : TatePower F I k J} (q : TateQuotient W X₀)
    {X : Over (Spec (CommRingCat.of k))} [GrpObj X]
    {o : X.left} {s : X.left ⟶ X.left} (D : Atlas X.left s o)
    {L : X.left.Modules} (van : ∀ j : OddIndex, affineAcyclic (OddCohomology.bundle L j))
    [IsCommMonObj X] [IsProper X.hom] [ConnectedSpace X.left] [IsAlgClosed k]
    (et : LocalFrameMap.oddEtale X) (free : LocalFrameMap.locallyFreeOne L)
    (B : Lifts L) (P : B.Graphs)

set_option maxHeartbeats 1000000

variable (labels : ThetaLabels B P X₀)

theorem TateQuotient.cechLevels_include (j : OddIndex) (x : firstCohomology X.hom D L) :
    includeOne (q.cechLevels D van et free B P labels) j (initial D L van et free x) =
      identify D L van et free j (fromBase D L van j x) :=
  Subtype.ext (initial_at D L van et free j x).symm

theorem TateQuotient.cechLevels_rr {R : Type} [CommRing R] [Algebra k R]
    (ι : (R →ₐ[k] k) ↪ X₀)
    (rr : ∀ j, FiniteDimensional k (OddCohomology.H D L j) ∧
      KernelDegree ι (j.n ^ 2) (Module.finrank k (OddCohomology.H D L j))) :
    (q.cechLevels D van et free B P labels).RiemannRoch ι := by
  intro j
  let e := identify D L van et free j
  obtain ⟨fin,h⟩ := rr j
  rw [e.finrank_eq] at h
  exact ⟨Module.Finite.equiv e,h⟩

end
end ACSP.Arithmetic.HamiltonSplit

