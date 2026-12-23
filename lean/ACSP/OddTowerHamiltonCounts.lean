import ACSP.OddTowerHamiltonEntire
import ACSP.DepthAway

/-! # Dimensions of first cohomology at every positive depth -/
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

def hamiltonOddTower {v : OddPlace F}
    (dense : DenseRange (diagonal B d)) (c : Integral B v.val)
    (V : OpenSubgroup (groups B d).H) (cp : IsCompact (V : Set (groups B d).H)) :=
  let z := splitFactor c d
  let _ : CompactSpace (ringAt v) := FiniteIdeles.local_compact v.val
  let int : Sp.Parameter.Integral (ringAt v) :=
    Balls.Local.integral (v.val.adicCompletionIntegers F).mem_or_inv_mem
  Sp.Parameter.Depth.atPlace z.factor z.inc z.pr int V cp dense

set_option maxHeartbeats 8000000 in
theorem hamilton_counts (ha : B.a = -1) (hb : B.b = -1)
    (neg : σ (d (.inl 0)).val < 0)
    (other : ∀ ν : F →+* ℝ, ν ≠ σ → 0 < ν (d (.inl 0)).val)
    (pos : ∀ i, i ≠ .inl 0 → d i = 1)
    (central : TheoremB.arithmeticC F) (spectral : TheoremB.spectralInputs F)
    (transfer : OddTowerTransfer A) (v : OddPlace F) :
    ∃ (dense : DenseRange (diagonal B d)) (c : Integral B v.val),
      ∀ (V : OpenSubgroup (groups B d).H) (cp : IsCompact (V : Set (groups B d).H))
        (π : (FieldAt v)ˣ) (unif : Valued.v π.val = WithZero.exp (-1 : ℤ)),
        Sp.Parameter.Depth.Formula v.val unif (hamiltonOddTower (v := v) dense c V cp) (Coeff 2) := by
  obtain ⟨gen,dense,c,ψ,base,coords⟩ :=
    hamilton_entire (d := d) (σ := σ) ha hb neg other pos central spectral transfer v
  refine ⟨dense,c,?_⟩
  intro V cp π unif
  let T := hamiltonOddTower (v := v) dense c V cp
  have := Generated.fg (diagonal B d) _ T.compact gen
  obtain ⟨K,⟨m⟩⟩ := coords _ T.compact T.whole_onto
  exact Sp.Parameter.Depth.from_coordinates v.val base (.inl 0) unif T m

end
end ACSP.Arithmetic.FiniteIsometries
