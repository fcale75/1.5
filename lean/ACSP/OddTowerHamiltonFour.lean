import ACSP.OddTowerHamiltonRank
import ACSP.OddTowerFourModels
import ACSP.OddTowerBlockScale

/-! # All characters in the four Weil models at an odd place for Hamilton forms

One splitting and one additive character serve for every compact
open level. The multiplicity set need not be finite.
-/
namespace ACSP.Arithmetic.FiniteIsometries
open Hermitian Hermitian.QuaternionModel NumberField IsDedekindDomain HeightOneSpectrum
open Topology Filter HamiltonSplit Sp
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D]
    [StarRing D] [Algebra F D] {B : QuaternionModel F D}
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
open Kernel OddDivision
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
variable [IsTotallyReal F] {d : Fin 3 ⊕ I → Fˣ}
    {σ : F →+* ℝ} {L : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {P : LocalGroups.LocalNorms (F := F) L} {A : LocalAlgebras B P}

set_option maxHeartbeats 8000000 in
theorem hamilton_four (ha : B.a = -1) (hb : B.b = -1)
    (neg : σ (d (.inl 0)).val < 0)
    (other : ∀ ν : F →+* ℝ, ν ≠ σ → 0 < ν (d (.inl 0)).val)
    (pos : ∀ i, i ≠ .inl 0 → d i = 1)
    (central : TheoremB.arithmeticC F) (spectral : TheoremB.spectralInputs F)
    (transfer : OddTowerTransfer A) (v : OddPlace F) :
    Generated (diagonal B d) ∧ DenseRange (diagonal B d) ∧
    ∃ (c : Integral B v.val) (ψ : FieldAt v → (Coeff 2)ˣ)
      (base : Sp.Parameter.Base (ringAt v) ψ) (a : Bool × Bool → (FieldAt v)ˣ),
      PlaneTest.Represents a ∧
      ∀ (U : OpenSubgroup (groups B d).H), IsCompact (U : Set (groups B d).H) →
      ∀ onto : Function.Surjective (p (diagonal B d) U),
      ∃ L : Type, Nonempty (Weil.Coordinates
        (V := X (GroupOf (diagonal B d) U) (p (diagonal B d) U).ker (Coeff 2)) L
        ((Kernel.adelic (Coeff 2) onto (ker_inner (p (diagonal B d) U))).comp
          (splitFactor c d).factor.incl) (fun j => base.action (.inl 0) (a j))) := by
  obtain ⟨gen,dense,c,ψ,base,rank⟩ :=
    hamilton_rank ha hb neg other pos central spectral transfer v
  obtain ⟨a,rep⟩ := PlaneTest.four_classes v.val base
  refine ⟨gen,dense,c,ψ,base,a,rep,?_⟩
  intro U cp onto
  exact PlaneTest.four_models base a rep (v.val.adicCompletionIntegers F).mem_or_inv_mem
    ((splitRows c).on_shears d) ((splitRows c).on_scales d)
    ((splitRows c).block_embedding d).continuous (rank U cp onto)

end
end ACSP.Arithmetic.FiniteIsometries
