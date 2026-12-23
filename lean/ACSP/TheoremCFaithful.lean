import ACSP.DihedralFaithfulKernel
import ACSP.TheoremBFaithfulOdd

/-! # Theorem C and the abelian quotient of the closed commutator subgroup
for any integral model with faithful generic action. -/
namespace ACSP.Arithmetic.Dihedral
open Hermitian Hermitian.QuaternionModel Hermitian.Trace Module Kernel Topology
open NumberField IsDedekindDomain Inversion Inversion.ProjectivePair.Cech Filter
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
attribute [local instance 2000] MulOpposite.instAlgebra
noncomputable section
open scoped TensorProduct
attribute [local instance 2100] HeightOneSpectrum.instAlgebraAdicCompletion
variable {r : ℕ} [Fact r.Prime] [Fact (2 < r)] {k : Type} [Field k] [CharP k r]
    [IsAlgClosed k] {D : Type} [DivisionRing D] [StarRing D] [Algebra ℚ D]
    (fixD : ScalarFixed ℚ D) (rankD : finrank ℚ D = 4) (real : RealDivision ℚ D)
    (ram : ∀ v : HeightOneSpectrum (𝓞 ℚ),
      NoZeroDivisors (v.adicCompletion ℚ ⊗[ℚ] D) ↔ (r : 𝓞 ℚ) ∈ v.asIdeal)
    {inv : AbelianInvariants k} (inputs : RationalInputs r k inv)
    [Algebra (ZMod r) k] [Algebra.IsAlgebraic (ZMod r) k]
    (omitQ : OmittedSplit ℚ)
    {V : Type} [AddCommGroup V]
open IntegralRows Principal

include fixD rankD real ram inputs omitQ


set_option maxHeartbeats 4700000 in
theorem faithful_acsp_not_csp [Module Dᵐᵒᵖ V]
    (H : RightForm D V) {σ : ℚ →+* ℝ} (sig : H.signature σ) (size : 3 ≤ finrank Dᵐᵒᵖ V)
    (A : Type) [CommRing A] [HopfAlgebra ℤ A] [Algebra.FiniteType ℤ A]
    (model : AffineGroup.faithfulModel A (definingAction H.left)) :
    let C := AffineGroup.congruenceKernel A
    Nonempty (Ab C ≃ₜ+ ZMod 2) ∧ Finite (Ab C) ∧ Infinite C ∧
      (∃ q : C →* Target r, Continuous q ∧ Function.Surjective q) ∧
      ∃ f : (commutator C).topologicalClosure →* Multiplicative (ℕ → ZMod r),
        Continuous f ∧ Function.Surjective f := by
  let R := (fixD.exists_model rankD).some
  have hr := R.definite_iff_tensor.mpr real
  have places := fun v => (R.divisionAt_iff_tensor v).trans (ram v)
  have hilb : TheoremB.hilbertInputs ℚ := fun B hd r l => (inputs.transfer B hd r l).hilbert
  have tr : TheoremB.oddTypes ℚ :=
    TheoremB.oddAlgebraic.types (TheoremB.hilbertInputs.algebraic hilb)
  let w := opposite_prime R places
  have div := (R.divisionAt_iff_tensor w.v).mp w.division
  have ab := TheoremB.faithful_odd (TheoremB.arithmeticC.central inputs.central) (TheoremB.allPlacesC.order inputs.mp)
    inputs.surface.geometric.picard.surfaces tr H sig size fixD rankD real A model
    (fixD.ramified rankD w.v w.odd div)
  obtain ⟨fd,m,dim,u,a,s,B,norm,all,_⟩ := rational_geometry hr places inputs H sig size omitQ
  let W := standardBox B.opposite (Fin 3 ⊕ Fin m) (s.diagonal m)
  have geom := all W.level W.level_compact
  obtain ⟨⟨e⟩,signed⟩ := faithful_signed s norm dim A model geom
  obtain ⟨d,_⟩ := geom
  have h := signed e d
  have inf := h.infinite
  obtain ⟨q,ct,sur,_⟩ := h
  exact ⟨ab.1,ab.2,inf,⟨q,ct,sur⟩,closed_commutator_quotient q ct sur⟩

end
end ACSP.Arithmetic.Dihedral
