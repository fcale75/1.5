import ACSP.InvertedAbelianAction

/-! # Finiteness after inversion and the action of the remaining places -/
namespace ACSP.Arithmetic
open Topology Kernel
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous Kernel.action
noncomputable section
variable {ι R E G : Type} [Group R] [Group E] [Group G] [TopologicalSpace E]
    [IsTopologicalGroup E] [TopologicalSpace G] {L : LocalGroups ι}

def NoFiniteImages (L : LocalGroups ι) : Prop :=
  ∀ v, ∀ {A : Type} [Group A] [Finite A] (f : L.G v →* A) (x : L.G v), f x = 1

theorem NoFiniteImages.trivial (localGroups : NoFiniteImages L)
    {A : Type} [Group A] [Finite A] (f : L.H →* A) (cl : IsClosed (f.ker : Set L.H))
    (x : L.H) : f x = 1 := by
  have h (v : ι) : (L.factor v).incl.range ≤ adelic (MonoidHom.id L.H) f.ker := by
    rw [adelic,Subgroup.map_id]
    rintro _ ⟨y,rfl⟩
    exact Subgroup.le_topologicalClosure _ (MonoidHom.mem_ker.mpr
      (localGroups v (f.comp (L.factor v).incl) y))
  have hx := factors_dense h x
  rw [adelic,Subgroup.map_id] at hx
  exact MonoidHom.mem_ker.mp (f.ker.topologicalClosure_minimal le_rfl cl hx)

theorem finite_ab_action (π : E →* G) (onto : Function.Surjective π) (op : IsOpenMap π)
    (trivial : ∀ {A : Type} [Group A] [Finite A] (f : G →* A),
      IsClosed (f.ker : Set G) → ∀ x, f x = 1)
    (fin : Finite (Ab π.ker)) : TrivialAbAction π := by
  let μ := MulAction.toPermHom E (Ab π.ker)
  have le : π.ker ≤ μ.ker := by
    intro g hg
    apply MonoidHom.mem_ker.mpr
    ext a
    obtain ⟨x,rfl⟩ := q_surject a
    change q π.ker ((⟨g,hg⟩ : π.ker) * x * (⟨g,hg⟩ : π.ker)⁻¹) = q π.ker x
    rw [map_mul,map_mul,map_inv,mul_right_comm,mul_inv_cancel,one_mul]
  let f := π.liftOfSurjective onto ⟨μ,le⟩
  have eq (g : E) : f (π g) = μ g :=
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ ⟨μ,le⟩ _
  have ct (x : π.ker) : Continuous (fun g : E => q π.ker (g • x)) := by
    apply Continuous.comp (show Continuous (q π.ker) from QuotientGroup.continuous_mk)
    apply Continuous.subtype_mk
    exact (continuous_id.mul continuous_const).mul continuous_id.inv
  have : T2Space (TopologicalAbelianization π.ker) := Kernel.hausdorff
  have cl : IsClosed (μ.ker : Set E) := by
    have e : (μ.ker : Set E) = ⋂ x : π.ker, {g : E | q π.ker (g • x) = q π.ker x} := by
      ext g
      rw [Set.mem_iInter]
      constructor
      · intro h x
        exact congrArg (fun u : Equiv.Perm (Ab π.ker) =>
          (u (Additive.ofMul (q π.ker x))).toMul) (MonoidHom.mem_ker.mp h)
      intro h
      apply MonoidHom.mem_ker.mpr
      ext a
      obtain ⟨x,rfl⟩ := q_surject a
      exact congrArg Additive.ofMul (h x)
    rw [e]
    exact isClosed_iInter fun x => isClosed_eq (ct x) continuous_const
  have cf : IsClosed (f.ker : Set G) := by
    rw [← isOpen_compl_iff]
    have e : (f.ker : Set G)ᶜ = π '' (μ.ker : Set E)ᶜ := by
      ext y
      obtain ⟨g,rfl⟩ := onto y
      constructor
      · exact fun h => ⟨g,fun m => h (MonoidHom.mem_ker.mpr
          ((eq g).trans (MonoidHom.mem_ker.mp m))),rfl⟩
      rintro ⟨a,h,ha⟩ m
      exact h (MonoidHom.mem_ker.mpr ((eq a).symm.trans (by rw [ha]; exact m)))
    rw [e]
    exact op _ cl.isOpen_compl
  intro a x
  have e : μ a = 1 := (eq a).symm.trans (trivial f cf (π a))
  have h : q π.ker (a • x) = q π.ker x := congrArg (fun u : Equiv.Perm (Ab π.ker) =>
    (u (Additive.ofMul (q π.ker x))).toMul) e
  rw [← div_eq_mul_inv]
  exact QuotientGroup.eq_iff_div_mem.mp h

def AbelianAway (ρ : R →* L.H) (v : ι) : Prop :=
  letI := (L.factor v).normal
  let H := (L.factor v).incl.range
  ∃ W : OpenSubgroup L.H, IsCompact (W : Set L.H) ∧
    TrivialAbAction (p ((QuotientGroup.mk' H).comp ρ) (awayLevel W H))

def FiniteAbAway (ρ : R →* L.H) (v : ι) : Prop :=
  letI := (L.factor v).normal
  let H := (L.factor v).incl.range
  ∃ W : OpenSubgroup L.H, IsCompact (W : Set L.H) ∧
    Finite (Ab (p ((QuotientGroup.mk' H).comp ρ) (awayLevel W H)).ker)

variable {ρ : R →* L.H} {v : ι}

theorem FiniteAbAway.abelian (h : FiniteAbAway ρ v) (dense : DenseRange ρ)
    (localGroups : NoFiniteImages L) : AbelianAway ρ v := by
  have := (L.factor v).normal
  have := factor_closed (L.factor v) (L.inclusion v) (L.projection v)
  obtain ⟨W,cw,fin⟩ := h
  let H := (L.factor v).incl.range
  have := away_disconnected W H cw
  let b := QuotientGroup.mk' H
  have cb : Continuous b := QuotientGroup.continuous_mk
  have onto := QuotientGroup.mk'_surjective H
  have d : DenseRange (b.comp ρ) := onto.denseRange.comp dense cb
  obtain ⟨surj,op,_⟩ := properties (b.comp ρ) (awayLevel W H) (cw.image cb) d
  refine ⟨W,cw,finite_ab_action _ surj op ?_ fin⟩
  intro A _ _ f cl x
  obtain ⟨y,rfl⟩ := onto x
  exact localGroups.trivial (f.comp b) (cl.preimage cb) y

theorem AbelianAway.centrality (h : AbelianAway ρ v) [Group.IsPerfect (L.G v)]
    (U : OpenSubgroup L.H) (cp : IsCompact (U : Set L.H)) (dense : DenseRange ρ)
    (perf : Dense (commutator L.H : Set L.H)) :
    Centrality (p ρ U).ker (p ρ U) (L.factor v).incl.range := by
  have := (L.factor v).normal
  have := factor_closed (L.factor v) (L.inclusion v) (L.projection v)
  have : Group.IsPerfect (L.factor v).incl.range := Group.IsPerfect.ofSurjective
    (f := (L.factor v).incl.rangeRestrict) (L.factor v).incl.rangeRestrict_surjective
  obtain ⟨onto,op,_⟩ := properties ρ U cp dense
  obtain ⟨W,cw,cen⟩ := h
  exact central_of_double (p ρ U) (L.factor v) (projection_continuous _ _) onto op perf
    (inverted_ab_commutator ρ U W _ cp cw dense cen)

end
end ACSP.Arithmetic
