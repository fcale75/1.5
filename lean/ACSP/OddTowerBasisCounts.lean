import ACSP.OddTowerBasisNormalizer

/-! # Principal levels in any local symplectic basis -/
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
open Sp.Parameter.Depth
variable {d : Fin 3 ⊕ I → Fˣ} {v : OddPlace F}

def basisTower (b : BasisChange (Fin 3 ⊕ I) (FieldAt v))
    (dense : DenseRange (diagonal B d)) (c : Integral B v.val)
    (V : OpenSubgroup (groups B d).H) (cp : IsCompact (V : Set (groups B d).H)) :=
  let z := b.place (splitFactor c d)
  let _ : CompactSpace (ringAt v) := FiniteIdeles.local_compact v.val
  let int : Sp.Parameter.Integral (ringAt v) :=
    Balls.Local.integral (v.val.adicCompletionIntegers F).mem_or_inv_mem
  Sp.Parameter.Depth.atPlace z.factor z.inc z.pr int V cp dense

def basisCounts (d : Fin 3 ⊕ I → Fˣ) (v : OddPlace F) (c : Integral B v.val)
    (b : BasisChange (Fin 3 ⊕ I) (FieldAt v)) : Prop :=
  ∀ (U : OpenSubgroup ((groups B d).factor v.val).proj.ker),
    IsCompact (U : Set ((groups B d).factor v.val).proj.ker) →
    ∀ π : (FieldAt v)ˣ, Valued.v π.val = WithZero.exp (-1 : ℤ) →
    ∃ Γ : ℕ → Subgroup (B.hermitian d).group,
      (∀ j x, x ∈ Γ j ↔ ((groups B d).factor v.val).away (diagonal B d x) ∈ U ∧
        Principal (ringAt v) (π.val^j) (b.conjugate.symm ((splitRows c).splitMap d x))) ∧
      (∀ j, FiniteDimensional (Coeff 2) (Cohom (Γ j) (Coeff 2))) ∧
      ThreeConstants (Ideal.absNorm v.val.asIdeal ^ Fintype.card (Fin 3 ⊕ I))
        (fun j => Module.finrank (Coeff 2) (Cohom (Γ j) (Coeff 2)))
        (oddSimilitude (B := B) (d := d) v U)

variable (b : BasisChange (Fin 3 ⊕ I) (FieldAt v))
    (dense : DenseRange (diagonal B d)) (c : Integral B v.val)
    (V : OpenSubgroup (groups B d).H) (cp : IsCompact (V : Set (groups B d).H))

theorem basis_away (x : (groups B d).H) :
    x ∈ (basisTower (v := v) b dense c V cp).B ↔
    ((groups B d).factor v.val).outside x ∈ V := by
  let _ : CompactSpace (ringAt v) := FiniteIdeles.local_compact v.val
  let int : Sp.Parameter.Integral (ringAt v) :=
    Balls.Local.integral (v.val.adicCompletionIntegers F).mem_or_inv_mem
  exact chart_condition (b.place (splitFactor c d)) int V cp dense x

theorem basis_normalizer
    (old : OddNormalizer v.val (hamiltonOddTower (v := v) dense c V cp)) :
    OddNormalizer v.val (basisTower (v := v) b dense c V cp) := by
  obtain ⟨s,t,val,odd,⟨n⟩⟩ := old
  refine ⟨s,t,val,odd,b.transport_normalizer _ _ ?_ (fun _ => rfl) n⟩
  intro g
  rw [basis_away]
  change _ ↔ (splitFactor c d).factor.outside g ∈ V
  rw [omit_chart]
  rfl

end
end ACSP.Arithmetic.FiniteIsometries
