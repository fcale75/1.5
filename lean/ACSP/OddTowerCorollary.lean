import ACSP.OddTowerRational
import ACSP.OddTowerThreeConstants

/-! # The odd tower formula with a purely rational normalizing condition -/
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
set_option maxHeartbeats 850000 in
theorem hamilton_odd_counts (ha : B.a = -1) (hb : B.b = -1)
    (neg : σ (d (.inl 0)).val < 0)
    (other : ∀ ν : F →+* ℝ, ν ≠ σ → 0 < ν (d (.inl 0)).val)
    (pos : ∀ i, i ≠ .inl 0 → d i = 1)
    (central : TheoremB.arithmeticC F) (spectral : TheoremB.spectralInputs F)
    (transfer : OddTowerTransfer A) (v : OddPlace F) :
    ∃ (dense : DenseRange (diagonal B d)) (c : Integral B v.val),
      ∀ (V : OpenSubgroup (groups B d).H) (cp : IsCompact (V : Set (groups B d).H))
        (π : (FieldAt v)ˣ) (unif : Valued.v π.val = WithZero.exp (-1 : ℤ)),
        ThreeConstants (Ideal.absNorm v.val.asIdeal ^ Fintype.card (Fin 3 ⊕ I))
          (hOne v.val unif (hamiltonOddTower (B := B) (d := d) (v := v) dense c V cp) (Coeff 2))
          (normalizesAway (B := B) (d := d) v V) := by
  obtain ⟨dense,c,formula⟩ :=
    hamilton_counts (d := d) (σ := σ) ha hb neg other pos central spectral transfer v
  refine ⟨dense,c,?_⟩
  intro V cp π unif
  obtain ⟨a,b,eq,r⟩ := formula V cp π unif
  apply additive_recursion _ _ _ a b eq
  intro h
  have : CharZero D := (RingHom.charZero_iff (algebraMap F D).injective).mp inferInstance
  have hd : B.definite := fun τ => by rw [ha,hb,map_neg,map_one]; constructor <;> norm_num
  have law := PositiveNorms.model (QuadraticForms.reduced_norm F) hd σ
  exact r (odd_normalizer (B := B) (d := d) (v := v) hd law pos dense c V cp h)

end
end ACSP.Arithmetic.FiniteIsometries
