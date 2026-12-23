import ACSP.OddTowerTensorChange
import ACSP.OddTowerCohomologyChange

/-! The embedding and the dimension formula after a rational isometry.
The local groups and the away normalizer are written in the given frame. -/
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

open Sp.Parameter.Depth

variable {R : Type} [Group R]
set_option maxHeartbeats 1600000

def rationalSummands (α : R ≃* (B.hermitian d).group) (v : OddPlace F) (c : Integral B v.val)
    (b : BasisChange (Fin 3 ⊕ I) (FieldAt v))
    {ψ : FieldAt v → (Coeff 2)ˣ} (base : Sp.Parameter.Base (ringAt v) ψ)
    (a : Bool × Bool → (FieldAt v)ˣ) : Prop :=
  ∀ U : OpenSubgroup (groups B d).H, IsCompact (U : Set (groups B d).H) →
    ∃ onto : Function.Surjective (p ((diagonal B d).comp α.toMonoidHom) U),
      Weil.tensorEmbedding
        (V := X (GroupOf ((diagonal B d).comp α.toMonoidHom) U) (p ((diagonal B d).comp α.toMonoidHom) U).ker (Coeff 2))
        ((Kernel.adelic (Coeff 2) onto (ker_inner (p ((diagonal B d).comp α.toMonoidHom) U))).comp
          (b.place (splitFactor c d)).factor.incl) (fun j => base.action (.inl 0) (a j))


def rationalCounts (α : R ≃* (B.hermitian d).group) (v : OddPlace F) (c : Integral B v.val)
    (b : BasisChange (Fin 3 ⊕ I) (FieldAt v)) : Prop :=
  ∀ (U : OpenSubgroup ((groups B d).factor v.val).proj.ker),
    IsCompact (U : Set ((groups B d).factor v.val).proj.ker) →
    ∀ π : (FieldAt v)ˣ, Valued.v π.val = WithZero.exp (-1 : ℤ) →
    ∃ Γ : ℕ → Subgroup R,
      (∀ j x, x ∈ Γ j ↔ ((groups B d).factor v.val).away (diagonal B d (α x)) ∈ U ∧
        Principal (ringAt v) (π.val^j) (b.conjugate.symm ((splitRows c).splitMap d (α x)))) ∧
      (∀ j, FiniteDimensional (Coeff 2) (Cohom (Γ j) (Coeff 2))) ∧
      ThreeConstants (Ideal.absNorm v.val.asIdeal ^ Fintype.card (Fin 3 ⊕ I))
        (fun j => Module.finrank (Coeff 2) (Cohom (Γ j) (Coeff 2)))
        (oddSimilitude (B := B) (d := d) v U)


theorem rational_tower (α : R ≃* (B.hermitian d).group)
    (ha : B.a = -1) (hb : B.b = -1)
    (neg : σ (d (.inl 0)).val < 0)
    (other : ∀ ν : F →+* ℝ, ν ≠ σ → 0 < ν (d (.inl 0)).val)
    (pos : ∀ i, i ≠ .inl 0 → d i = 1)
    (central : TheoremB.arithmeticC F) (spectral : TheoremB.spectralInputs F)
    (transfer : OddTowerTransfer A) (v : OddPlace F) :
    ∃ (c : Integral B v.val) (ψ : FieldAt v → (Coeff 2)ˣ)
      (base : Sp.Parameter.Base (ringAt v) ψ) (a : Bool × Bool → (FieldAt v)ˣ),
      PlaneTest.Represents a ∧
      ∀ b : BasisChange (Fin 3 ⊕ I) (FieldAt v),
        rationalSummands (B := B) (d := d) α v c b base a ∧ rationalCounts (B := B) (d := d) α v c b := by
  obtain ⟨_,dense,c,ψ,base,a,rep,all⟩ :=
    all_symplectic_bases ha hb neg other pos central spectral transfer v
  refine ⟨c,ψ,base,a,rep,fun b => ?_⟩
  obtain ⟨emb,cnt⟩ := all b
  constructor
  · exact tensor_in_coordinates (k := Coeff 2) (diagonal B d) α
      (b.place (splitFactor c d)).factor.incl (fun j => base.action (.inl 0) (a j)) dense emb
  intro U cu π unif
  obtain ⟨Γ,mem,fin,counts⟩ := cnt U cu π unif
  exact ⟨fun j => (Γ j).comap α.toMonoidHom,fun j x => mem j (α x),
    transport_counts (Coeff 2) α Γ fin counts⟩

end
end ACSP.Arithmetic.FiniteIsometries
