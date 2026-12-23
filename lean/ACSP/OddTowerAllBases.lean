import ACSP.OddTowerSection
import ACSP.OddTowerBasisCounts

/-! # The four summands and the cohomology formula in all symplectic bases -/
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

def basisSummands (d : Fin 3 ⊕ I → Fˣ) (v : OddPlace F) (c : Integral B v.val)
    (b : BasisChange (Fin 3 ⊕ I) (FieldAt v))
    {ψ : FieldAt v → (Coeff 2)ˣ} (base : Sp.Parameter.Base (ringAt v) ψ)
    (a : Bool × Bool → (FieldAt v)ˣ) : Prop :=
  ∀ U : OpenSubgroup (groups B d).H, IsCompact (U : Set (groups B d).H) →
    ∃ onto : Function.Surjective (p (diagonal B d) U),
      Weil.tensorEmbedding
        (V := X (GroupOf (diagonal B d) U) (p (diagonal B d) U).ker (Coeff 2))
        ((Kernel.adelic (Coeff 2) onto (ker_inner (p (diagonal B d) U))).comp
          (b.place (splitFactor c d)).factor.incl) (fun j => base.action (.inl 0) (a j))

set_option maxHeartbeats 8000000 in
theorem all_symplectic_bases (ha : B.a = -1) (hb : B.b = -1)
    (neg : σ (d (.inl 0)).val < 0)
    (other : ∀ ν : F →+* ℝ, ν ≠ σ → 0 < ν (d (.inl 0)).val)
    (pos : ∀ i, i ≠ .inl 0 → d i = 1)
    (central : TheoremB.arithmeticC F) (spectral : TheoremB.spectralInputs F)
    (transfer : OddTowerTransfer A) (v : OddPlace F) :
    Generated (diagonal B d) ∧ DenseRange (diagonal B d) ∧
    ∃ (c : Integral B v.val) (ψ : FieldAt v → (Coeff 2)ˣ)
      (base : Sp.Parameter.Base (ringAt v) ψ) (a : Bool × Bool → (FieldAt v)ˣ),
      PlaneTest.Represents a ∧
      ∀ b : BasisChange (Fin 3 ⊕ I) (FieldAt v),
        basisSummands d v c b base a ∧ basisCounts d v c b := by
  obtain ⟨gen,dense,c,ψ,base,rank⟩ :=
    hamilton_rank ha hb neg other pos central spectral transfer v
  obtain ⟨a,rep⟩ := PlaneTest.four_classes v.val base
  refine ⟨gen,dense,c,ψ,base,a,rep,?_⟩
  intro b
  have coords :
      ∀ (U : OpenSubgroup (groups B d).H), IsCompact (U : Set (groups B d).H) →
      ∀ onto : Function.Surjective (p (diagonal B d) U),
      ∃ L : Type, Nonempty (Weil.Coordinates
        (V := X (GroupOf (diagonal B d) U) (p (diagonal B d) U).ker (Coeff 2)) L
        ((Kernel.adelic (Coeff 2) onto (ker_inner (p (diagonal B d) U))).comp
          (b.place (splitFactor c d)).factor.incl) (fun j => base.action (.inl 0) (a j))) := by
    intro U cp onto
    exact PlaneTest.four_models base a rep (v.val.adicCompletionIntegers F).mem_or_inv_mem
      ((splitRows c).on_shears d) ((splitRows c).on_scales d)
      ((splitRows c).block_embedding d).continuous (b.local_rank (rank U cp onto))
  constructor
  · intro U cp
    have onto := (Arithmetic.properties (diagonal B d) U cp dense).1
    exact ⟨onto,Weil.sum_of_projections (coords U cp onto)⟩
  intro U cu π unif
  obtain ⟨V,cp,away⟩ := away_extension (groups B d) v.val U cu
  let T := basisTower (B := B) (d := d) (v := v) b dense c V cp
  refine abstract_counts v T gen π unif
    (fun x => ((groups B d).factor v.val).away (diagonal B d x) ∈ U)
    (fun x => b.conjugate.symm ((splitRows c).splitMap d x))
    (fun x => (basis_away (v := v) b dense c V cp _).trans (away _))
    (fun x => congrArg b.conjugate.symm (split_rational c d x)) _ _ ?_
  have := Generated.fg (diagonal B d) _ T.compact gen
  obtain ⟨_,⟨m⟩⟩ := Weil.forget_parameters (base.action (.inl 0)) a
    (coords _ T.compact T.whole_onto)
  obtain ⟨r,l,eq,recurs⟩ := Sp.Parameter.Depth.from_coordinates v.val base (.inl 0) unif T m
  apply additive_recursion _ _ _ r l eq
  intro h
  have : CharZero D := (RingHom.charZero_iff (algebraMap F D).injective).mp inferInstance
  have hd : B.definite := fun τ => by rw [ha,hb,map_neg,map_one]; constructor <;> norm_num
  have law := PositiveNorms.model (QuadraticForms.reduced_norm F) hd σ
  have old := odd_normalizer (B := B) (d := d) (v := v) hd law pos dense c V cp
    (normal_at_away (v := v) V U away h)
  exact recurs (basis_normalizer (v := v) b dense c V cp old)

end
end ACSP.Arithmetic.FiniteIsometries
