import ACSP.CentralAwayFixed

/-!
# The action after inverting one place

Let P be the preimage of a perfect local factor H in the full completion E.
The quotient by the closure of [P,P] is itself a quotient of the arithmetic
completion away from H. Indeed the enlarged lattice has relatively compact
image, since [P,P] projects onto H. The inverted kernel maps into the
abelian image of P. Its topological abelianization therefore suffices.
-/
namespace ACSP.Arithmetic
open Topology Set Kernel Detection
open scoped commutatorElement
attribute [local instance] Kernel.conjugation
noncomputable section

def TrivialAbAction {E G : Type} [Group E] [Group G] [TopologicalSpace E]
    [IsTopologicalGroup E] (π : E →* G) : Prop :=
  ∀ (a : E) (x : π.ker), (a • x)*x⁻¹ ∈ (commutator π.ker).topologicalClosure

variable {R G : Type} [Group R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [TotallyDisconnectedSpace G] (ρ : R →* G) (U W : OpenSubgroup G)
    (H : Subgroup G) [H.Normal] [IsClosed (H : Set G)] [Group.IsPerfect H]
    (cp : IsCompact (U : Set G)) (cw : IsCompact (W : Set G)) (dense : DenseRange ρ)

include cp cw dense in
theorem inverted_ab_projection :
    let q := QuotientGroup.mk' H
    let σ := q.comp ρ
    let V := awayLevel W H
    let P := H.comap (p ρ U)
    ∃ F : GroupOf ρ U →* GroupOf σ V, Continuous F ∧ p σ V ∘ F = q ∘ p ρ U ∧
      ∀ z : (p σ V).ker, z ∈ (commutator (p σ V).ker).topologicalClosure →
        ∀ y, F y = z.val → y ∈ closure ((⁅P,P⁆ : Subgroup (GroupOf ρ U)) : Set (GroupOf ρ U)) := by
  have := away_disconnected W H cw
  let π := p ρ U
  let P := H.comap π
  let D := (⁅P,P⁆).topologicalClosure
  have : D.Normal := Subgroup.is_normal_topologicalClosure _
  have : IsClosed (D : Set (GroupOf ρ U)) := Subgroup.isClosed_topologicalClosure _
  have := away_disconnected (⟨level ρ U,level_open ρ U⟩ : OpenSubgroup (GroupOf ρ U))
    D (compact ρ U cp)
  let q := QuotientGroup.mk' H
  let σ := q.comp ρ
  let V := awayLevel W H
  let b := QuotientGroup.mk' D
  have cq : Continuous q := QuotientGroup.continuous_mk
  have cb : Continuous b := QuotientGroup.continuous_mk
  have cv : IsCompact (V : Set (G ⧸ H)) := cw.image cq
  have d : DenseRange σ := (QuotientGroup.mk'_surjective H).denseRange.comp dense cq
  have full : H ≤ D.map π := (perfect_image π H (properties ρ U cp dense).1).trans
    (Subgroup.map_mono (Subgroup.le_topologicalClosure _))
  let K := W.toSubgroup.comap π
  have ck : IsCompact (K : Set (GroupOf ρ U)) :=
    (properties ρ U cp dense).2.2.isCompact_preimage cw
  have sub (r : lattice σ V) : (b.comp (j ρ U)) r.val ∈ K.map b := by
    have m : ρ r.val ∈ W.toSubgroup ⊔ H :=
      (show lattice σ V ≤ (W.toSubgroup ⊔ H).comap ρ from le_of_eq (away_lattice ρ W H)) r.property
    obtain ⟨w,hw,h,hh,eq⟩ := Subgroup.mem_sup_of_normal_right.mp m
    obtain ⟨y,hy,rfl⟩ := full hh
    refine ⟨j ρ U r.val * y⁻¹,?_,?_⟩
    · change π (j ρ U r.val * y⁻¹) ∈ W
      rw [map_mul,map_inv,show π (j ρ U r.val) = ρ r.val from rfl,← eq,mul_inv_cancel_right]
      exact hw
    · rw [map_mul,map_inv,show b y = 1 from (QuotientGroup.eq_one_iff y).mpr hy,inv_one,mul_one]
      rfl
  obtain ⟨g,cg,eg⟩ := extend_lattice σ V cv (b.comp (j ρ U)) (K.map b) (ck.image cb) sub
  have cπ : Continuous π := projection_continuous _ _
  have le : D ≤ (q.comp π).ker := by
    apply Subgroup.topologicalClosure_minimal
    · apply (Subgroup.commutator_le_self P).trans
      intro z hz
      exact (QuotientGroup.eq_one_iff (π z)).mpr hz
    · exact isClosed_singleton.preimage (cq.comp cπ)
  let l := QuotientGroup.lift D (q.comp π) le
  have cl : Continuous l := (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr (cq.comp cπ)
  have sq : l ∘ g = p σ V := (rational_dense σ (cosetAction σ V)).equalizer
    (cl.comp cg) (projection_continuous _ _) (funext fun r => by
      exact congrArg l (eg r))
  have lift (y : (p σ V).ker) : ∃ z ∈ P, b z = g y.val := by
    obtain ⟨z,ez⟩ := QuotientGroup.mk'_surjective D (g y.val)
    refine ⟨z,(QuotientGroup.eq_one_iff (π z)).mp ?_,ez⟩
    change l (b z) = 1
    rw [show b z = g y.val from ez]
    exact (congrFun sq _).trans (MonoidHom.mem_ker.mp y.property)
  let f := g.comp (p σ V).ker.subtype
  have kill : (commutator (p σ V).ker).topologicalClosure ≤ f.ker := by
    apply Subgroup.topologicalClosure_minimal
    · rw [commutator_def]
      apply Subgroup.commutator_le.mpr
      intro y _ z _
      obtain ⟨u,hu,eu⟩ := lift y
      obtain ⟨v,hv,ev⟩ := lift z
      rw [MonoidHom.mem_ker,map_commutatorElement]
      change ⁅g y.val,g z.val⁆ = 1
      rw [← eu,← ev,← map_commutatorElement]
      exact (QuotientGroup.eq_one_iff _).mpr
        (Subgroup.le_topologicalClosure _ (Subgroup.commutator_mem_commutator hu hv))
    · exact isClosed_singleton.preimage (cg.comp continuous_subtype_val)
  obtain ⟨F,ct,eq⟩ := extend_lattice ρ U cp (j σ V)
    ((awayLevel U H).toSubgroup.comap (p σ V))
    ((properties σ V cv d).2.2.isCompact_preimage (cp.image cq))
    (fun r => ⟨ρ r.val,r.property,rfl⟩)
  have square : p σ V ∘ F = q ∘ p ρ U := (rational_dense ρ (cosetAction ρ U)).equalizer
    ((projection_continuous _ _).comp ct) (cq.comp (projection_continuous _ _))
    (funext fun r => congrArg (p σ V) (eq r))
  have comp : g ∘ F = b := (rational_dense ρ (cosetAction ρ U)).equalizer
    (cg.comp ct) cb (funext fun r => (congrArg g (eq r)).trans (eg r))
  refine ⟨F,ct,square,fun z hz y ey => ?_⟩
  apply (QuotientGroup.eq_one_iff (N := D) y).mp
  exact (congrFun comp y).symm.trans ((congrArg g ey).trans (MonoidHom.mem_ker.mp (kill hz)))

include cp cw dense in
theorem inverted_ab_commutator
    (triv : TrivialAbAction (p ((QuotientGroup.mk' H).comp ρ) (awayLevel W H)))
    (a : GroupOf ρ U) (x : (p ρ U).ker) :
    ⁅a,x.val⁆ ∈ closure ((⁅H.comap (p ρ U),H.comap (p ρ U)⁆ :
      Subgroup (GroupOf ρ U)) : Set (GroupOf ρ U)) := by
  let q := QuotientGroup.mk' H
  let σ := q.comp ρ
  let V := awayLevel W H
  obtain ⟨F,_,square,kill⟩ := inverted_ab_projection ρ U W H cp cw dense
  have fx : F x.val ∈ (p σ V).ker := by
    rw [MonoidHom.mem_ker,show p σ V (F x.val) = q (p ρ U x.val) from congrFun square _,
      MonoidHom.mem_ker.mp x.property,map_one]
  exact kill _ (triv (F a) ⟨_,fx⟩) _ (map_commutatorElement F a x.val)

end
end ACSP.Arithmetic
