import ACSP.OddTowerAmbient
import ACSP.OddTowerLocalRank
import ACSP.OddTowerLattice

/-! # The arithmetic rank theorem in all dimensions over every totally real field

Fix one odd place. The same character and splitting work at all
levels, including levels with a prescribed component at this place. -/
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
theorem hamilton_rank (ha : B.a = -1) (hb : B.b = -1)
    (neg : σ (d (.inl 0)).val < 0)
    (other : ∀ ν : F →+* ℝ, ν ≠ σ → 0 < ν (d (.inl 0)).val)
    (pos : ∀ i, i ≠ .inl 0 → d i = 1)
    (central : TheoremB.arithmeticC F) (spectral : TheoremB.spectralInputs F)
    (transfer : OddTowerTransfer A) (v : OddPlace F) :
    Generated (diagonal B d) ∧ DenseRange (diagonal B d) ∧
    ∃ (c : Integral B v.val) (ψ : FieldAt v → (Coeff 2)ˣ)
      (base : Sp.Parameter.Base (ringAt v) ψ),
      ∀ (U : OpenSubgroup (groups B d).H), IsCompact (U : Set (groups B d).H) →
      ∀ onto : Function.Surjective (p (diagonal B d) U),
      PlaneTest.LocalRank (I := Fin 3 ⊕ I) (P := FieldAt v)
        (V := X (GroupOf (diagonal B d) U) (p (diagonal B d) U).ker (Coeff 2)) base.add
        ((Kernel.adelic (Coeff 2) onto (ker_inner (p (diagonal B d) U))).comp
          (splitFactor c d).factor.incl) := by
  have : CharZero D := (RingHom.charZero_iff (algebraMap F D).injective).mp inferInstance
  have hd : B.definite := fun τ => by rw [ha,hb,map_neg,map_one]; constructor <;> norm_num
  have law := PositiveNorms.model (QuadraticForms.reduced_norm F) hd σ
  have h₁ := pos (.inl 1) (by simp)
  have h₂ := pos (.inl 2) (by simp)
  have one : 0 < σ (d (.inl 1)).val := by simp [h₁]
  have dense := (strong_indefinite (d := d) (i := .inl 0) (j := .inl 1) law neg one).dense
  have h := plane_inputs (d := d ∘ Sum.inl) hd law neg other h₁ h₂ central spectral
    (transfer.conductors hd law (d ∘ Sum.inl))
  have split := exists_integral B v.val ha hb v.property
  let C := secondBall split.some (d ∘ Sum.inl) A v.property
  have base : Sp.Parameter.Base (ringAt v) C.ψ := by
    unfold ringAt
    rw [← second_ring split.some (d ∘ Sum.inl) A v.property]
    exact C.base
  refine ⟨ambient_generated (d := d) ha hb neg other pos,dense,split.some,C.ψ,base,?_⟩
  intro U cp onto
  exact PlaneTest.local_of_rank (I := Fin 3 ⊕ I) (P := FieldAt v) (δ := diagonal B d)
    (U := U) base.add cp dense onto (splitFactor split.some d).factor
    (splitFactor split.some d).inc (split_central hd law neg one central cp dense split.some)
    (h.higher_rank ha hb hd law neg pos central cp dense onto v split)

end
end ACSP.Arithmetic.FiniteIsometries
