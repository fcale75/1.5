import ACSP.DihedralDeuring
import ACSP.DefiniteGeneration

/-! # Both reflections at the auxiliary rational level -/
namespace ACSP.Arithmetic.Dihedral
open Hermitian Hermitian.QuaternionModel Hermitian.Orders Module Kernel Topology
open NumberField IsDedekindDomain Inversion Inversion.ProjectivePair.Cech
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
noncomputable section
variable {r : ℕ} [Fact r.Prime] [Fact (2 < r)] {k : Type} [Field k] [CharP k r]
    [IsAlgClosed k] {D : Type} [DivisionRing D] [StarRing D] [Algebra ℚ D]
    (B : QuaternionModel ℚ D) (hd : B.definite)
    (ram : ∀ v : HeightOneSpectrum (𝓞 ℚ), B.divisionAt v ↔ (r : 𝓞 ℚ) ∈ v.asIdeal)

/-- External inputs for the auxiliary rational group. Theorem B supplies
the arithmetic part with the same hypotheses as in its odd-place case. -/
structure RationalInputs (r : ℕ) [Fact r.Prime] (k : Type) [Field k] [CharP k r]
    [IsAlgClosed k] (inv : AbelianInvariants k) : Prop where
  central : TheoremB.arithmeticC ℚ
  surface : TheoremB.spectralInputs ℚ
  transfer : TheoremB.oddPlaceInputs ℚ
  mp : TheoremB.allPlacesC ℚ
  laws : AbelianLaws inv
  pic : picardVarieties k
  closed : principalClosed inv
  perfect : pointPerfection k
  curve : Deuring r inv

attribute [local instance 2000] MulOpposite.instAlgebra
variable [NeZero (2 : k)] {inv : AbelianInvariants k} (inputs : RationalInputs r k inv)
    (k₀ : Type) [Field k₀] [Finite k₀] [Algebra k₀ k] [Algebra.IsAlgebraic k₀ k]
    [CharZero D] [CharZero Dᵐᵒᵖ] {V : Type} [AddCommGroup V] [Module Dᵐᵒᵖ V]
    [FiniteDimensional Dᵐᵒᵖ V] {H : Form Dᵐᵒᵖ V} {P : H.UnitPair} {m : ℕ} (A : P.Frame m)
    {t : V} {b : ℚ} (s : Signature H (algebraMap ℚ ℝ) t b)
    (size : 3 + m = finrank Dᵐᵒᵖ V)
local notation "law" => PositiveNorms.model (QuadraticForms.reduced_norm ℚ)
  (hd : B.opposite.definite) (algebraMap ℚ ℝ)
local notation "τ" => isometryDiagonal s law size
local notation "G" => FiniteIsometries.groups B.opposite (s.diagonal m)
variable {Γ X : Type} [Group Γ] [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    [T2Space X] [TotallyDisconnectedSpace X] {δ : Γ →* X} {U : OpenSubgroup X}
    {j₀ : Γ →* H.group} {η : X →* (FiniteIsometries.groups B.opposite (s.diagonal m)).H} {L₀ L₁ S₀ : Subgroup Γ}

include k₀ inputs A ram in
set_option maxHeartbeats 2400000 in
theorem rational_pair (cp : IsCompact (U : Set X)) (dense : DenseRange δ)
    (ct : Continuous η) (eq : ∀ x, (τ) (j₀ x) = η (δ x))
    (d : CircleGenerator (GroupOf δ U) (Arithmetic.p δ U).ker)
    (plane : PlaneIn δ (τ) η S₀)
    (first : ∀ x ∈ L₀, Commute (j₀ x) P.s₀)
    (second : ∀ x ∈ L₁, Commute (j₀ x) (P.U * P.s₀)) :
    Nonempty (ReflectedAction d.sign (inside δ U L₀) (inside δ U L₁) k) := by
  obtain ⟨T,_,data⟩ := Orders.Coordinates.auxiliary_lattice A B s law size
    (r := r) hd (fun v => (ram v).mp) 2
  let : Fact T.p.Prime := ⟨T.prime⟩
  obtain ⟨split,W,cw,level,C,approx⟩ := data
  have : SecondCountableTopology (G).H := FiniteIsometries.second B.opposite (s.diagonal m) W cw
  have h : B.opposite.definite := hd
  obtain ⟨full,perf⟩ := signature_arithmetic s law size h
  have gen := HamiltonSplit.generated_degree_one s law size h (Module.finrank_self ℚ)
  have : Group.FG (A.levelTwo (inclusion T.S)) := by
    rw [level]
    exact Generated.fg (τ) W cw gen
  obtain ⟨E⟩ := inputs.curve B hd ram T.S T.maximal
  have bound := odd_bound s h size (opposite_prime B ram) inputs.central inputs.surface
    inputs.transfer inputs.mp W cw
  exact Orders.AuxiliaryOrder.LatticeAction.ordered_pair cw level C inputs.laws inputs.pic
    inputs.closed E k₀ approx inputs.perfect bound (metaplectic_order s h size W cw inputs.mp)
    full cp dense ct eq d plane first second

end
end ACSP.Arithmetic.Dihedral
