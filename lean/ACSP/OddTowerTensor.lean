import ACSP.WeilTensorSum
import ACSP.OddTowerHamiltonFour

/-! # The four summands in the odd-place theorem -/
namespace ACSP.Weil
open scoped TensorProduct DirectSum
noncomputable section
variable {k G Y V C : Type} [Field k] [Group G]
    [AddCommGroup V] [Module k V] [AddCommGroup Y] [Module k Y]

/-- The multiplicity spaces have arbitrary bases. The action on them is trivial. -/
def tensorEmbedding (ρ : G →* V ≃ₗ[k] V) (ω : C → G →* Y ≃ₗ[k] Y) : Prop :=
  ∃ (J : C → Type) (f : V →ₗ[k] ⨁ c : C, Y ⊗[k] (J c →₀ k)),
    Function.Injective f ∧ ∀ g x c,
      f (ρ g x) c = TensorProduct.map (ω c g).toLinearMap LinearMap.id (f x c)

theorem Coordinates.tensorEmbedding [Fintype C] {I : Type}
    {ρ : G →* V ≃ₗ[k] V} {ω : C → G →* Y ≃ₗ[k] Y} (D : Coordinates I ρ ω) :
    Weil.tensorEmbedding ρ ω :=
  ⟨_,D.embedding,D.embedding_injective,D.embedding_equiv⟩

end
end ACSP.Weil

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


set_option maxHeartbeats 5000000

def fourSummands (d : Fin 3 ⊕ I → Fˣ) (v : OddPlace F) (c : Integral B v.val)
    {ψ : FieldAt v → (Coeff 2)ˣ} (base : Sp.Parameter.Base (ringAt v) ψ)
    (a : Bool × Bool → (FieldAt v)ˣ) : Prop :=
  ∀ U : OpenSubgroup (groups B d).H, IsCompact (U : Set (groups B d).H) →
    ∃ onto : Function.Surjective (p (diagonal B d) U),
      Weil.tensorEmbedding
        (V := X (GroupOf (diagonal B d) U) (p (diagonal B d) U).ker (Coeff 2))
        ((Kernel.adelic (Coeff 2) onto (ker_inner (p (diagonal B d) U))).comp
          (splitFactor c d).factor.incl) (fun j => base.action (.inl 0) (a j))

theorem hamilton_tensor (ha : B.a = -1) (hb : B.b = -1)
    (neg : σ (d (.inl 0)).val < 0)
    (other : ∀ ν : F →+* ℝ, ν ≠ σ → 0 < ν (d (.inl 0)).val)
    (pos : ∀ i, i ≠ .inl 0 → d i = 1)
    (central : TheoremB.arithmeticC F) (spectral : TheoremB.spectralInputs F)
    (transfer : OddTowerTransfer A) (v : OddPlace F) :
    ∃ (c : Integral B v.val) (ψ : FieldAt v → (Coeff 2)ˣ)
      (base : Sp.Parameter.Base (ringAt v) ψ) (a : Bool × Bool → (FieldAt v)ˣ),
      PlaneTest.Represents a ∧ fourSummands d v c base a := by
  obtain ⟨_,dense,c,ψ,base,a,rep,coords⟩ :=
    hamilton_four (d := d) (σ := σ) ha hb neg other pos central spectral transfer v
  refine ⟨c,ψ,base,a,rep,?_⟩
  intro U cp
  have onto := (Arithmetic.properties (diagonal B d) U cp dense).1
  obtain ⟨_,⟨m⟩⟩ := coords U cp onto
  exact ⟨onto,m.tensorEmbedding⟩

end
end ACSP.Arithmetic.FiniteIsometries
