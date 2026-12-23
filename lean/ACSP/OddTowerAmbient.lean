import ACSP.OddTowerTwoSplittings
import ACSP.OddTowerHigherRank

/-! # All odd places of an arbitrary Hamilton group

The same integral splitting is used for the ambient group and the
plane. The level on the plane is the inverse image of the original
level, which is compact by properness of the adelic inclusion. -/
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
variable [IsTotallyReal F] [CharZero D] {d : Fin 3 ⊕ I → Fˣ}
    {σ : F →+* ℝ} {L : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {P : LocalGroups.LocalNorms (F := F) L} {A : LocalAlgebras B P}
    {U : OpenSubgroup (groups B d).H}
local notation "π₀" => p (diagonal B d) U

set_option maxHeartbeats 8500000 in
theorem PlaneInputs.higher_rank (h : PlaneInputs (d ∘ Sum.inl) A)
    (ha : B.a = -1) (hb : B.b = -1) (hd : B.definite) (law : B.NormTheorem)
    (neg : σ (d (.inl 0)).val < 0) (pos : ∀ i, i ≠ .inl 0 → d i = 1)
    (central : TheoremB.arithmeticC F) (cp : IsCompact (U : Set (groups B d).H))
    (dense : DenseRange (diagonal B d)) (onto : Function.Surjective π₀)
    (v : OddPlace F) (split : Nonempty (Integral B v.val)) :
    ∀ (x : X (GroupOf (diagonal B d) U) (MonoidHom.ker π₀) (Coeff 2))
      (M : Matrix (Fin 3 ⊕ I) (Fin 3 ⊕ I) (FieldAt v)), M.IsSymm →
      PlaneTest.frequency (secondBall split.some (d ∘ Sum.inl) A v.property).d.add
        ((Kernel.adelic (Coeff 2) onto (ker_inner π₀)).comp
          (splitFactor split.some d).factor.incl) M x → M.rank ≤ 1 := by
  let e := blockInclusion B d
  let V := OpenSubgroup.comap e.hom e.continuous U
  have cv : IsCompact (V : Set (groups B (d ∘ Sum.inl)).H) := e.compact _ cp
  have sur := (properties (diagonal B (d ∘ Sum.inl)) V cv h.dense).1
  have h₁ := pos (.inl 1) (by simp)
  have h₂ := pos (.inl 2) (by simp)
  have one : 0 < σ (d (.inl 1)).val := by simp [h₁]
  obtain ⟨w,ne⟩ := another_odd v
  let a := (exists_integral B w.val ha hb w.property).some
  let c := split.some
  let W := splitFactor a d
  let R := splitFactor c d
  let T := splitFactor c (d ∘ Sum.inl)
  have cw := split_central hd law neg one central cp dense a
  have cr := split_central hd law neg one central cp dense c
  have low := h.odd_rank cv h₁ h₂ hd law sur v split
  exact rank_from_plane (δ := diagonal B d) (δ' := diagonal B (d ∘ Sum.inl))
    (U := U) (V := V) (P := FieldAt w) (Q := FieldAt v) (k := Coeff 2)
    pos hd law cp dense onto cv h.dense sur e.hom e.continuous
    (block_diagonal B d) (fun _ hg => hg)
    (splitRows a) (splitRows c) (v.val.denseRange_algebraMap F)
    W.factor R.factor T.factor (split_rational a d) (split_rational c d)
    cw cr (R.disjoint W ne) R.embedding R.pr T.inc (split_part c d) (split_incl c d)
    (secondBall c (d ∘ Sum.inl) A v.property).d v.p (v.nonzero (Coeff 2))
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one v.decay) low

end
end ACSP.Arithmetic.FiniteIsometries
