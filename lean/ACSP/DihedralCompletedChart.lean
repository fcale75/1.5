import ACSP.DihedralOrderChart
import ACSP.DegreeOneEmbeddings
import ACSP.CompletionComparison

/-! # A continuous splitting in the coordinates of the rational prime -/
namespace ACSP.Hermitian.Orders
open Module Submodule Matrix
open scoped Matrix Quaternion
noncomputable section
variable {F : Type} [Field F] [NumberField F] {D : Type} [DivisionRing D] [StarRing D] [Algebra F D]
    {p : ℕ} [Fact p.Prime]
open NumberField IsDedekindDomain Topology Arithmetic QuaternionModel
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable (B : QuaternionModel F D) (v : HeightOneSpectrum (𝓞 F))
local notation "Kᵥ" => v.adicCompletion F
local notation "ι" => algebraMap F (v.adicCompletion F)

structure SplitChart (p : ℕ) [Fact p.Prime] where
  δ : B.completed v ≃+* Matrix (Fin 2) (Fin 2) ℚ_[p]
  adj : ∀ x, δ (star x) = (δ x).adjugate
  ct : Continuous δ
  ci : Continuous δ.symm

namespace SplitChart
variable {B v}

def change (C : SplitChart B v p) (c : Basis (Fin 2) ℚ_[p] (Fin 2 → ℚ_[p])) :
    SplitChart B v p where
  δ := C.δ.trans (inBasis c).toRingEquiv
  adj x := by
    change inBasis c (C.δ (star x)) = (inBasis c (C.δ x)).adjugate
    rw [C.adj,inBasis_adj]
  ct := (inBasis c).toLinearEquiv.toContinuousLinearEquiv.continuous.comp C.ct
  ci := C.ci.comp (inBasis c).symm.toLinearEquiv.toContinuousLinearEquiv.continuous

def rational (C : SplitChart B v p) :
    D →+* Matrix (Fin 2) (Fin 2) ℚ_[p] :=
  C.δ.toRingHom.comp (B.toLocal (ι))

theorem conjugate (C : SplitChart B v p) (x : D) :
    C.rational (star x) = (C.rational x).adjugate := by
  change C.δ (B.toLocal (ι) (star x)) = _
  rw [B.local_star,C.adj]
  rfl

theorem chart_continuous {K : Type} [NontriviallyNormedField K] [CompleteSpace K] {a b : K}
    (e : ℍ[K,a,b] ≃ₐ[K] Matrix (Fin 2) (Fin 2) K) :
    Continuous e ∧ Continuous e.symm :=
  ⟨e.toLinearEquiv.toContinuousLinearEquiv.continuous,
    e.symm.toLinearEquiv.toContinuousLinearEquiv.continuous⟩

def transport (C : HamiltonSplit.Integral B v)
    (e : Kᵥ ≃+* ℚ_[p]) (ct : Continuous e) (ci : Continuous e.symm) :
    SplitChart B v p where
  δ := C.δ.toRingEquiv.trans e.mapMatrix
  adj x := by
    change e.toRingHom.mapMatrix (C.δ (star x)) = (e.toRingHom.mapMatrix (C.δ x)).adjugate
    rw [C.adj,RingHom.map_adjugate]
  ct := (chart_continuous C.δ).1.matrix_map ct
  ci := (chart_continuous C.δ).2.comp
    (continuous_id.matrix_map ci)

end SplitChart
end
end ACSP.Hermitian.Orders
