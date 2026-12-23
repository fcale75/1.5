import ACSP.DihedralTraceActions

/-! # The dihedral quotient and the separation theorem for a base change -/
namespace ACSP.Arithmetic.Dihedral
open Hermitian Hermitian.QuaternionModel Hermitian.Trace Module Kernel Topology
open NumberField IsDedekindDomain Inversion Inversion.ProjectivePair.Cech Filter
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
attribute [local instance 2000] MulOpposite.instAlgebra
noncomputable section
variable {r : ℕ} [Fact r.Prime] [Fact (2 < r)] {k : Type} [Field k] [CharP k r]
    [IsAlgClosed k] {D : Type} [DivisionRing D] [StarRing D] [Algebra ℚ D]
    {R : QuaternionModel ℚ D} (hr : R.definite)
    (ram : ∀ v : HeightOneSpectrum (𝓞 ℚ), R.divisionAt v ↔ (r : 𝓞 ℚ) ∈ v.asIdeal)
variable [NeZero (2 : k)] {inv : AbelianInvariants k} (inputs : RationalInputs r k inv)
    (k₀ : Type) [Field k₀] [Finite k₀] [Algebra k₀ k] [Algebra.IsAlgebraic k₀ k]
    [CharZero D] [CharZero Dᵐᵒᵖ] {F E V : Type} [Field F] [NumberField F] [IsTotallyReal F]
    [DivisionRing E] [StarRing E] [Algebra F E] [CharZero E] [AddCommGroup V]
    [Module E V] [FiniteDimensional E V]
    {B : QuaternionModel F E} {H : Form E V} (M : BaseChange R.opposite B)
    {σ : F →+* ℝ} {u : V} {a : F} {m : ℕ} (sig : Signature H σ u a)
    (hd : B.definite) (dim : 3 + m = finrank E V)
local notation "law" => PositiveNorms.model (QuadraticForms.reduced_norm F) hd σ
local notation "δ" => isometryDiagonal sig law dim
local notation "G" => FiniteIsometries.groups B (sig.diagonal m)
open FiniteIsometries

include M hr ram inputs k₀ in
set_option maxHeartbeats 2900000 in
theorem geometry_from_trace
    (aux : ∀ (n : ℕ) (d : Fin 3 ⊕ Fin n → ℚˣ), ∀ᶠ v in cofinite, AtOdd.degreeOne v →
      TrivialAway (FiniteIsometries.diagonal R.opposite d) v)
    (U : OpenSubgroup (G).H) (cp : IsCompact (U : Set (G).H))
    (mp : TheoremB.allPlacesC F)
    (away : ∀ᶠ v in cofinite, AtOdd.degreeOne v →
      TrivialAway (FiniteIsometries.diagonal B (sig.diagonal m)) v) :
    ∃ d : CircleGenerator (GroupOf (δ) U) (p (δ) U).ker,
      (∀ S J, RationalSpace H σ S → RationalSpace H σ J → Separated H σ S J →
        Distinguishes r d.sign (subspaceKernel H (δ) U S) (subspaceKernel H (δ) U J)) ∧
      (∀ S J, RationalSpace H σ (S ⊔ J) →
        ¬ Distinguishes r d.sign (subspaceKernel H (δ) U S) (subspaceKernel H (δ) U J)) ∧
      Infinite (congruence (δ) U cp).ker ∧
      ∃ q : (congruence (δ) U cp).ker →* Target r, Continuous q ∧ Function.Surjective q ∧
        ∀ c, (q c).right = d.sign (kernelEquiv (δ) U cp c) := by
  apply geometry_from_actions sig hd dim r k U cp mp away
  exact trace_actions hr ram inputs k₀ M sig hd dim aux U cp

end
end ACSP.Arithmetic.Dihedral
