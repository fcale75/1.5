import ACSP.OddTowerAdelicBlock
import ACSP.OddTowerHamiltonPlane
import ACSP.HamiltonPrimeLevels

/-! # A second odd place and local centrality in all dimensions -/
namespace ACSP.Arithmetic.FiniteIsometries
open Hermitian Hermitian.QuaternionModel NumberField IsDedekindDomain HeightOneSpectrum
open Topology Filter HamiltonSplit Sp
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D]
    [StarRing D] [Algebra F D] {B : QuaternionModel F D}
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
open Kernel
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous

theorem another_odd (v : OddPlace F) : ∃ w : OddPlace F, v.val ≠ w.val := by
  obtain ⟨p,hp,lt,⟨τ⟩⟩ := Auxiliary.large_embedding F (max 2 v.p)
  have odd := hp.out.odd_of_ne_two (ne_of_gt ((le_max_left _ _).trans_lt lt))
  have : Fact v.p.Prime := ⟨v.prime⟩
  refine ⟨⟨Auxiliary.EmbeddingPrime.place τ.toRingHom,
    Residues.odd_of_mem ⟨p,odd⟩ _ (Auxiliary.EmbeddingPrime.over τ.toRingHom)⟩,?_⟩
  exact (Auxiliary.EmbeddingPrime.away τ.toRingHom v.over
    (ne_of_gt ((le_max_right _ _).trans_lt lt))).symm

variable {d : I → Fˣ} {σ : F →+* ℝ} {U : OpenSubgroup (groups B d).H}

theorem split_central [Nontrivial I] (hd : B.definite) (law : B.NormTheorem)
    {i j : I} (neg : σ (d i).val < 0) (pos : 0 < σ (d j).val)
    (central : TheoremB.arithmeticC F)
    (cp : IsCompact (U : Set (groups B d).H)) (dense : DenseRange (diagonal B d))
    {v : HeightOneSpectrum (𝓞 F)} (c : Integral B v) :
    Centrality (p (diagonal B d) U).ker (p (diagonal B d) U)
      (splitFactor c d).factor.incl.range := by
  let _ := B.field_condition
  have h := central_at_finite_place B d σ law neg pos
    ((from_affine B d (central.central _ _ _ σ)).rank hd) v
  have := perfect_at B d law v
  rw [(splitFactor c d).range]
  exact h.centrality _ _ v cp dense (dense_commutator B d law)

end
end ACSP.Arithmetic.FiniteIsometries
