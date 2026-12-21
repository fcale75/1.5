import ACSP.AdelicNormalGeneration

/-! # Trivial action on the abelianized kernel from one orbit

The centralizer of the kernel maps onto the congruence completion.
Every element upstairs therefore acts by an inner automorphism on
the kernel. No simplicity theorem for the rational group is needed.
-/
namespace ACSP.Arithmetic
open Topology Kernel Detection
open scoped commutatorElement
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section

variable {E G : Type} [Group E] [Group G] [TopologicalSpace E] [IsTopologicalGroup E]

theorem trivial_of_centralizer (π : E →* G)
    (surj : ∀ g, g ∈ (Subgroup.centralizer (π.ker : Set E)).map π) :
    TrivialAbAction π := by
  intro a x
  obtain ⟨b,hb,eq⟩ := surj (π a)
  let c : π.ker := ⟨a*b⁻¹,by rw [MonoidHom.mem_ker,map_mul,map_inv,eq,mul_inv_cancel]⟩
  have fix : b • x = x := by
    apply Subtype.ext
    change b * x.val * b⁻¹ = x.val
    rw [← Subgroup.mem_centralizer_iff.mp hb x.val x.property,mul_inv_cancel_right]
  have act : a • x = c.val • x := by
    conv_lhs => rw [← show c.val * b = a from inv_mul_cancel_right a b,mul_smul,fix]
  rw [act]
  exact (commutator π.ker).le_topologicalClosure
    (Subgroup.commutator_mem_commutator (Subgroup.mem_top c) (Subgroup.mem_top x))

variable {ι R : Type} [Group R] {L : LocalGroups ι} (ρ : R →* L.H) (v : ι)

def OpenOrbitAway (S : Subgroup R) : Prop :=
  letI := (L.factor v).normal
  let H := (L.factor v).incl.range
  ∃ U : OpenSubgroup L.H, IsCompact (U : Set L.H) ∧
    OpenOrbit ((QuotientGroup.mk' H).comp ρ) (awayLevel U H) S

theorem OpenOrbitAway.abelian (S : Subgroup R) (orb : OpenOrbitAway ρ v S)
    (dense : DenseRange ρ) (perf : ∀ w, Group.IsPerfect (L.G w))
    (simple : ∀ w, CentralOrFull (L.G w)) (t : R) (fix : ∀ g ∈ S, Commute g t)
    (nc : ∀ w, (L.factor w).proj (ρ t) ∉ Subgroup.center (L.G w)) :
    AbelianAway ρ v := by
  have := (L.factor v).normal
  have := factor_closed (L.factor v) (L.inclusion v) (L.projection v)
  obtain ⟨U,cp,h⟩ := orb
  let H := (L.factor v).incl.range
  have := away_disconnected U H cp
  let q := QuotientGroup.mk' H
  let σ := q.comp ρ
  let V := awayLevel U H
  have cq : Continuous q := QuotientGroup.continuous_mk
  have d : DenseRange σ := (QuotientGroup.mk'_surjective H).denseRange.comp dense cq
  have cv : IsCompact (V : Set (L.H ⧸ H)) := cp.image cq
  let π := p σ V
  let Z := Subgroup.centralizer (π.ker : Set (GroupOf σ V))
  have z : j σ V t ∈ Z := h.commutes σ V S cv t fix
  obtain ⟨onto,_,proper⟩ := properties σ V cv d
  have zn : Z.Normal := inferInstance
  have : (Z.map π).Normal := zn.map π onto
  have closed : IsClosed (Z.map π : Set (L.H ⧸ H)) :=
    proper.isClosedMap _ (Set.isClosed_centralizer _)
  have mem : ρ t ∈ (Z.map π).comap q := ⟨_,z,rfl⟩
  have top := adelic_normal_generation perf simple ((Z.map π).comap q)
    (closed.preimage cq) mem nc
  refine ⟨U,cp,trivial_of_centralizer π ?_⟩
  intro g
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective H g
  exact (show x ∈ (Z.map π).comap q by rw [top]; trivial)

end
end ACSP.Arithmetic
