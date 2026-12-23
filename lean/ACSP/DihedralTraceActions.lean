import ACSP.DihedralRationalPair
import ACSP.DihedralTraceAway
import ACSP.DihedralTraceConstruction
import ACSP.DihedralGeometryActions

/-! # The trace form gives the two reflections for every separated pair -/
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
set_option maxHeartbeats 4200000 in
theorem trace_actions
    (away : ∀ (n : ℕ) (d : Fin 3 ⊕ Fin n → ℚˣ), ∀ᶠ v in cofinite, AtOdd.degreeOne v →
      TrivialAway (FiniteIsometries.diagonal R.opposite d) v)
    (U : OpenSubgroup (G).H) (cp : IsCompact (U : Set (G).H))
    (d : CircleGenerator (GroupOf (δ) U) (p (δ) U).ker) :
    ActionsOnDisjoint H (δ) U σ d.sign k := by
  let : Module Dᵐᵒᵖ V := overRationals (V := V) M
  have compat := scalar_action (V := V) M
  obtain ⟨fd,rank⟩ := restricted_dimension M compat
  have big : 2 ≤ finrank ℚ F * finrank E V :=
    le_trans (by omega : 2 ≤ finrank E V)
      (Nat.le_mul_of_pos_left _ Module.finrank_pos)
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le big
  have size : 3 + n = finrank Dᵐᵒᵖ (V × Dᵐᵒᵖ) := by
    rw [finrank_prod,finrank_self,rank]
    omega
  have h : R.opposite.definite := hr
  have norm := PositiveNorms.model (QuadraticForms.reduced_norm ℚ) h (algebraMap ℚ ℝ)
  obtain ⟨v,b,s⟩ := auxiliary_signature M compat sig h
  obtain ⟨η,ct,eq,plane⟩ := trace_away M compat sig law dim s norm size (away n _)
  have dense := (signature_arithmetic sig law dim hd).1
  intro L J l j sep
  obtain ⟨A⟩ := trace_frame M compat sig l.1 j.1 sep h norm hn.symm
  exact rational_pair R hr ram inputs k₀ A.frame s size (L₀ := fixingSpace H L)
    (L₁ := fixingSpace H J) (j₀ := auxiliary M H compat) cp dense ct.continuous eq d plane
    A.first_commutes A.second_commutes

end
end ACSP.Arithmetic.Dihedral
