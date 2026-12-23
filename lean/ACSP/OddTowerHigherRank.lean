import ACSP.OddTowerSeparation
import ACSP.OddTowerPrescribed
import ACSP.OddTowerBlockShear
import ACSP.PlaneTransfer

/-! # The rank bound in any dimension from the bound for one plane

Use two distinct split factors. Only the prescribed factor must come
with a topology and a dense field embedding. The other one detects
the noncentral point reflection. -/
namespace ACSP.Arithmetic
open Sp Topology Detection Kernel Hermitian Hermitian.QuaternionModel Filter
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section

variable {F D J G H : Type} [Field F] [CharZero F] [DivisionRing D] [StarRing D] [Algebra F D]
    [CharZero D] {B : QuaternionModel F D} [Fintype J] [DecidableEq J] {d : Fin 3 ⊕ J → Fˣ}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [TotallyDisconnectedSpace H]
    {δ : (B.hermitian d).group →* G} {δ' : (B.hermitian (d ∘ Sum.inl)).group →* H}
    {U : OpenSubgroup G} {V : OpenSubgroup H}
    {P Q k : Type} [Field P] [CharZero P] [NontriviallyNormedField Q] [CharZero Q]
    [CompleteSpace Q] [Field k] [IsAlgClosed k] {ψ : Q → kˣ}

set_option maxHeartbeats 6100000 in
theorem rank_from_plane
    (positive : ∀ i, i ≠ Sum.inl 0 → d i = 1) (hd : B.definite) (norm : B.NormTheorem)
    (cp : IsCompact (U : Set G)) (dense : DenseRange δ) (onto : Function.Surjective (p δ U))
    (cv : IsCompact (V : Set H)) (dense' : DenseRange δ') (sur : Function.Surjective (p δ' V))
    (η : H →* G) (cont : Continuous η) (eq : ∀ x, δ (B.block d x) = η (δ' x))
    (lev : ∀ g ∈ V, η g ∈ U)
    (a : SplitAtPlace B P) (c : SplitAtPlace B Q) (dc : DenseRange c.σ)
    (w : Factor (GroupSp (Fin 3 ⊕ J) P) G) (v : Factor (GroupSp (Fin 3 ⊕ J) Q) G)
    (l : Factor (GroupSp (Fin 3) Q) H)
    (aw : ∀ g, w.proj (δ g) = a.splitMap d g)
    (av : ∀ g, v.proj (δ g) = c.splitMap d g)
    (cw : Centrality (p δ U).ker (p δ U) w.incl.range)
    (cen : Centrality (p δ U).ker (p δ U) v.incl.range)
    (apart : ∀ g, v.proj (w.incl g) = 1)
    (emb : IsEmbedding v.incl) (ct : Continuous v.proj) (cl : Continuous l.incl)
    (compat : ∀ b, η (l.incl (l.proj b)) = v.part (η b))
    (inc : ∀ g, η (l.incl g) = v.incl (c.splitBlock d g))
    (A : CharacterData ψ) (t : ℕ) (tk : (t : k) ≠ 0)
    (lim : Tendsto (fun m : ℕ => (t : Q)^m) atTop (𝓝 0))
    (low : ∀ x (M : Shear.Mat Q), M.IsSymm →
      freq A.add ((Kernel.adelic k sur (ker_inner (p δ' V))).comp l.incl) M x → M.rank ≤ 1) :
    ∀ x (M : Matrix (Fin 3 ⊕ J) (Fin 3 ⊕ J) Q), M.IsSymm →
      PlaneTest.frequency A.add ((Kernel.adelic k onto (ker_inner (p δ U))).comp v.incl) M x →
      M.rank ≤ 1 := by
  obtain ⟨φ,cf,rat,sq⟩ := completion_map δ' V cv δ U cp (i := B.block d) cont eq lev
  have := compact_kernel δ U cp
  have := compact_kernel δ' V cv
  have prop := properties δ U cp dense
  have prop' := properties δ' V cv dense'
  let s := j δ U (B.pointAt d (.inl 0))
  have ref : SplitReflection (p δ U) w v s := by
    refine ⟨cw,cen,?_,emb.continuous⟩
    rw [show w.proj (p δ U s) = _ from aw (B.pointAt d (.inl 0))]
    exact a.point_signs d _ (j := .inl 1) (by simp)
  have ne : A.t ≠ 1 := by
    intro h
    have r := A.lim
    simp only [h,one_pow] at r
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds r)
  obtain ⟨u,tor,_,⟨g,rfl⟩,hu⟩ := c.prescribed_torus (p := p δ U) (j := j δ U) v
    onto (Units.mk0 A.t A.nz) A.lim ne av
  have inside : p δ U u ∈ (η.comp l.incl).range := ⟨g,(inc g).trans hu⟩
  have el : IsEmbedding (η.comp l.incl) := by
    rw [show η.comp l.incl = v.incl.comp (c.splitBlock d) from MonoidHom.ext inc]
    exact emb.comp (c.block_embedding d)
  have pos := c.prescribed_position (φ := φ) (p := p δ U) (j := j δ U) v positive
    hd norm dc emb.continuous ct av (fun g => ⟨_,rat g⟩)
  have sep := separate_at (j := j δ U) (rational_dense δ (cosetAction δ U))
    prop.2.2 prop.2.1 onto U.toSubgroup cp (U.isOpen.mem_nhds U.one_mem) ref tor apart
    (emb.continuous.comp ct) cf sq sur l compat el inside pos _ inc k
  intro x M sym occ
  exact PlaneTest.rank_bound A t tk lim _
    (fun y => (smooth_adelic sur prop'.2.1 (ker_inner (p δ' V)) y).comp_continuous cl)
    low _ (c.on_shears d)
    (fun y => (smooth_adelic onto prop.2.1 (ker_inner (p δ U)) y).comp_continuous
      (emb.continuous.comp (c.block_embedding d).continuous)) sep sym occ

end
end ACSP.Arithmetic
