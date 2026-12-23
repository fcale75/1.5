import ACSP.OddTowerTensor
import ACSP.OddTowerAway

/-! # The odd-place embedding and its cohomology corollary for the same splitting -/
namespace ACSP.Weil
variable {k G Y V C B : Type} [Field k] [Group G] [Fintype C]
    [AddCommGroup V] [Module k V] [AddCommGroup Y] [Module k Y]
    {ρ : G →* V ≃ₗ[k] V} {ω : C → G →* Y ≃ₗ[k] Y}

theorem sum_of_projections (p : ∃ J : Type, Nonempty (Coordinates J ρ ω)) :
    tensorEmbedding ρ ω := by
  obtain ⟨_,⟨m⟩⟩ := p
  exact m.tensorEmbedding

omit [Fintype C] in
theorem forget_parameters (τ : B → G →* Y ≃ₗ[k] Y) (a : C → B)
    (p : ∃ J : Type, Nonempty (Coordinates J ρ (fun c => τ (a c)))) :
    ∃ J : Type, Nonempty (Coordinates J ρ τ) := by
  obtain ⟨J,⟨m⟩⟩ := p
  exact ⟨J,⟨m.reindex a (fun _ => rfl)⟩⟩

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


open Sp.Parameter.Depth
set_option maxHeartbeats 5600000 in
theorem odd_embedding_and_counts (ha : B.a = -1) (hb : B.b = -1)
    (neg : σ (d (.inl 0)).val < 0)
    (other : ∀ ν : F →+* ℝ, ν ≠ σ → 0 < ν (d (.inl 0)).val)
    (pos : ∀ i, i ≠ .inl 0 → d i = 1)
    (central : TheoremB.arithmeticC F) (spectral : TheoremB.spectralInputs F)
    (transfer : OddTowerTransfer A) (v : OddPlace F) :
    ∃ (c : Integral B v.val) (ψ : FieldAt v → (Coeff 2)ˣ)
      (base : Sp.Parameter.Base (ringAt v) ψ) (a : Bool × Bool → (FieldAt v)ˣ),
      PlaneTest.Represents a ∧ fourSummands d v c base a ∧ awayCounts d v c := by
  obtain ⟨gen,dense,c,ψ,base,a,rep,coords⟩ :=
    hamilton_four (d := d) (σ := σ) ha hb neg other pos central spectral transfer v
  refine ⟨c,ψ,base,a,rep,?_,counts_at_away (B := B) (d := d) (v := v) gen dense c ?_⟩
  · intro U cp
    have onto := (Arithmetic.properties (diagonal B d) U cp dense).1
    exact ⟨onto,Weil.sum_of_projections (coords U cp onto)⟩
  intro V cp π unif
  let T := hamiltonOddTower (B := B) (d := d) (v := v) dense c V cp
  have := Generated.fg (diagonal B d) _ T.compact gen
  obtain ⟨_,⟨m⟩⟩ := Weil.forget_parameters (base.action (.inl 0)) a
    (coords _ T.compact T.whole_onto)
  obtain ⟨r,b,eq,recurs⟩ := Sp.Parameter.Depth.from_coordinates v.val base (.inl 0) unif T m
  apply additive_recursion _ _ _ r b eq
  intro h
  have : CharZero D := (RingHom.charZero_iff (algebraMap F D).injective).mp inferInstance
  have hd : B.definite := fun τ => by rw [ha,hb,map_neg,map_one]; constructor <;> norm_num
  have law := PositiveNorms.model (QuadraticForms.reduced_norm F) hd σ
  exact recurs (odd_normalizer (B := B) (d := d) (v := v) hd law pos dense c V cp h)

end
end ACSP.Arithmetic.FiniteIsometries
