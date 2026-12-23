import ACSP.OddTowerFactor
import ACSP.OddTowerLevel
import ACSP.OddTowerRight
import ACSP.OddTowerHamiltonCounts

/-! # The rational normalizing condition involves no choice of splitting -/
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

def normalizesAway (v : OddPlace F) (V : OpenSubgroup (groups B d).H) : Prop :=
  ∃ (s : Fˣ) (t : ℤ) (T : ((Fin 3 ⊕ I) → D) ≃ₗ[D] ((Fin 3 ⊕ I) → D))
    (sim : ∀ x y, (B.hermitian d).h (T x) (T y) = s.val • (B.hermitian d).h x y),
    Valued.v (algebraMap F (FieldAt v) s.val) = WithZero.exp (-t) ∧ t % 2 = 1 ∧
    ∀ x, ((groups B d).factor v.val).outside
      (diagonal B d ((B.hermitian d).similarityAction T sim x)) ∈ V ↔
        ((groups B d).factor v.val).outside (diagonal B d x) ∈ V

theorem omit_chart {ι W : Type} [Group W] [TopologicalSpace W] {L : LocalGroups ι}
    (z : L.Place W) (x : L.H) :
    z.factor.outside x = (L.factor z.v).outside x := by
  change x * ((L.factor z.v).incl (z.chart (z.chart.symm ((L.factor z.v).proj x))))⁻¹ = _
  rw [ContinuousMulEquiv.apply_symm_apply]
  rfl

set_option maxHeartbeats 510000 in
theorem odd_normalizer (hd : B.definite) (norm : B.NormTheorem)
    (pos : ∀ i, i ≠ .inl 0 → d i = 1)
    (dense : DenseRange (diagonal B d)) (c : Integral B v.val)
    (V : OpenSubgroup (groups B d).H) (cp : IsCompact (V : Set (groups B d).H))
    (h : normalizesAway (B := B) (d := d) v V) :
    OddNormalizer v.val (hamiltonOddTower (B := B) (d := d) (v := v) dense c V cp) := by
  obtain ⟨s,t,T,sim,val,odd,away⟩ := h
  obtain ⟨b,hb⟩ := multiplier_norm (d := d) (s := s) hd norm (.inl 0) (.inl 1) (.inl 2)
    (by simp) (by simp) (by simp) pos T sim
  obtain ⟨a,ha⟩ := (B.hermitian d).similarity_inner (s := s) T (rightScale b) sim
    (B.right_similarity d b hb)
  let u := Units.map (algebraMap F (FieldAt v)).toMonoidHom s
  let z := splitFactor c d
  let _ : CompactSpace (ringAt v) := FiniteIdeles.local_compact v.val
  let int : Sp.Parameter.Integral (ringAt v) :=
    Balls.Local.integral (v.val.adicCompletionIntegers F).mem_or_inv_mem
  refine ⟨u,t,val,odd,?_⟩
  unfold hamiltonOddTower
  refine normalizer_at_level (δ := diagonal B d) (P := FieldAt v) (I := Fin 3 ⊕ I)
    z.factor z.inc z.pr int V cp dense (s := u)
    ((B.hermitian d).similarityAction T sim)
    (B.scalarAction d b hb) a (adelicScale B d b hb) ha (scale_square B d b hb) ?_
    (rightMatrix B d b v.val c) (right_matrix_mult B d b hb v.val c)
    (right_matrix_act B d b hb v.val c)
  intro x
  simp only [omit_chart z]
  exact away x

end
end ACSP.Arithmetic.FiniteIsometries
