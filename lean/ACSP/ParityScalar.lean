import ACSP.ParityMinus

/-! # Local scalar matrices are single components of central ideles -/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel Picard Depth ClassSet
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
open Module SplitUnitary Sp.Line HamiltonSplit
open scoped Quaternion NumberField.AdeleRing
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ}
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {P : LocalGroups.LocalNorms (F := F) L} {J : LocalAlgebras B P}
    {r v : HeightOneSpectrum (𝓞 F)}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Kᵥ" => v.adicCompletion F
local notation "Oᵥ" => v.adicCompletionIntegers F
local notation "Dᵥ" => B.completed v
local notation "Kᵣ" => r.adicCompletion F
local notation "Dᵣ" => B.completed r
namespace FiniteIsometries
open AmbientPlane.LocalActions

open TwoLines FiniteIdeles

open IsLocalRing
local notation "κᵥ" => ResidueField (v.adicCompletionIntegers F)
namespace AtOdd
variable (J : LocalAlgebras B P) (d : Fin 3 → Fˣ) (c : Integral B v)
    (odd : (2 : 𝓞 F) ∉ v.asIdeal)


theorem scalar_single (u : Kᵥˣ) : (L.factor v).incl (J.scalar v u) ∈ J.points.scalar.range := by
  classical
  let f := Pi.mulSingle (M := fun q : Pl => (q.adicCompletion F)ˣ) v u
  let a : FiniteIdeles.Product F := RestrictedProduct.mk f (by
    filter_upwards [eventually_cofinite_ne v] with w ne
    change f w ∈ localUnits w
    rw [show f w = 1 from Pi.mulSingle_eq_of_ne ne _]
    exact (localUnits w).one_mem)
  refine ⟨(coordinates F).symm a,?_⟩
  apply RestrictedProduct.ext
  intro w
  change J.scalar w (component w ((coordinates F).symm a)) =
    (L.factor w).proj ((L.factor v).incl (J.scalar v u))
  rw [← coordinates_apply,MulEquiv.apply_symm_apply]
  by_cases e : w = v
  · subst w
    rw [(L.factor v).left]
    exact congrArg (J.scalar v) (show f v = u from Pi.mulSingle_eq_same _ _)
  rw [L.disjoint e,show a w = 1 from (show f w = 1 from Pi.mulSingle_eq_of_ne e _),map_one]

theorem scalar_matrix (u : Kᵥˣ) :
    ((secondGL c d J).chart.symm (J.scalar v u)).val = u.val • (1 : SplitUnitary.Two Kᵥ) := by
  change (turned c d (J.model v (J.scalar v u))).val = _
  rw [J.scalar_apply]
  let a := localDiagonal d (algebraMap F Kᵥ) 2
  change (turn a).val * c.δ (algebraMap Kᵥ Dᵥ u.val) * (turn a).inv = _
  rw [AlgEquiv.commutes,Algebra.algebraMap_eq_smul_one,Matrix.mul_smul,Matrix.mul_one,
    Matrix.smul_mul,Units.val_inv]

theorem scalar_range (h : GL (Fin 2) Kᵥ) (b : Kᵥ)
    (eq : h.val = b • (1 : SplitUnitary.Two Kᵥ)) :
    (secondGL c d J).factor.incl h ∈ J.points.scalar.range := by
  have nz : b ≠ 0 := by
    rintro rfl
    rw [zero_smul] at eq
    exact h.ne_zero eq
  let u := Units.mk0 b nz
  have e : (secondGL c d J).chart h = J.scalar v u := by
    apply (secondGL c d J).chart.symm.injective
    rw [ContinuousMulEquiv.symm_apply_apply]
    exact Units.ext (eq.trans (scalar_matrix J d c u).symm)
  change (L.factor v).incl ((secondGL c d J).chart h) ∈ _
  rw [e]
  exact scalar_single J u

end AtOdd

end FiniteIsometries
end
end ACSP.Arithmetic

