import ACSP.OddTowerIntrinsicNormalizer
import ACSP.OddTowerFrameChange
import ACSP.FrameSignature
import ACSP.OddTowerParity
import ACSP.TheoremA

/-! # Section 4 for a right Hermitian space

Use the same rational isometry for every prime, symplectic basis and
away level. Both the lattices and the normalizing similitude are now
in the original Hermitian space. -/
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


variable {W : Type} [AddCommGroup W] [Module D W] {H : Form D W}
set_option maxHeartbeats 3600000

def originalCounts (α : H.group ≃* (B.hermitian d).group) (v : OddPlace F) (c : Integral B v.val)
    (b : BasisChange (Fin 3 ⊕ I) (FieldAt v)) : Prop :=
  ∀ (U : OpenSubgroup ((groups B d).factor v.val).proj.ker),
    IsCompact (U : Set ((groups B d).factor v.val).proj.ker) →
    ∀ π : (FieldAt v)ˣ, Valued.v π.val = WithZero.exp (-1 : ℤ) →
    ∃ Γ : ℕ → Subgroup H.group,
      (∀ j x, x ∈ Γ j ↔ ((groups B d).factor v.val).away (diagonal B d (α x)) ∈ U ∧
        Principal (ringAt v) (π.val^j) (b.conjugate.symm ((splitRows c).splitMap d (α x)))) ∧
      (∀ j, FiniteDimensional (Coeff 2) (Cohom (Γ j) (Coeff 2))) ∧
      ThreeConstants (Ideal.absNorm v.val.asIdeal ^ Fintype.card (Fin 3 ⊕ I))
        (fun j => Module.finrank (Coeff 2) (Cohom (Γ j) (Coeff 2)))
        (oddMultiplier (B := B) (d := d) (H := H) α v U)



theorem in_frame (α : (B.hermitian d).group ≃* H.group)
    (f : ((Fin 3 ⊕ I) → D) ≃ₗ[D] W)
    (iso : ∀ x y, H.h (f x) (f y) = (B.hermitian d).h x y)
    (act : ∀ g x, (α g).val (f x) = f (g.val x))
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
        rationalSummands (B := B) (d := d) α.symm v c b base a ∧
        originalCounts (B := B) (d := d) (H := H) α.symm v c b := by
  obtain ⟨c,ψ,base,a,rep,all⟩ :=
    rational_tower (B := B) (d := d) α.symm ha hb neg other pos central spectral transfer v
  refine ⟨c,ψ,base,a,rep,fun b => ⟨(all b).1,?_⟩⟩
  intro U cu π hv
  obtain ⟨Γ,mem,fin,l,t,eq,normal⟩ := (all b).2 U cu π hv
  exact ⟨Γ,mem,fin,l,t,eq,fun h => normal
    (normal_in_coordinates (B := B) (d := d) (H := H) α f iso act v U h)⟩

end
end ACSP.Arithmetic.FiniteIsometries
