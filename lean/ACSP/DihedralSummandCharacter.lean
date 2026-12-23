import ACSP.DihedralSummandDescent
import ACSP.DihedralInvariantSign
import ACSP.ArithmeticFunctor

/-! # Restriction through the auxiliary group

Only one plane in the closure of the rational subgroup is needed. Its
image must be a long root at a place detecting the metaplectic kernel.
The original rational group need not satisfy ACSP.
-/
namespace ACSP.Arithmetic.Dihedral
open Kernel Detection Topology
attribute [local instance] Kernel.conjugation
noncomputable section
variable {R G T A : Type} [Group R] [Group G] [Group T] [Group A]
    [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace A] [IsTopologicalGroup A]
    {ρ : R →* G} {U : OpenSubgroup G} {σ : T →* A} {V : OpenSubgroup A} {η : G →* A}

def PlaneIn (ρ : R →* G) (σ : T →* A) (η : G →* A) (S : Subgroup R) : Prop :=
  ∃ (L P : Type) (_ : Group L) (_ : Group P) (_ : TopologicalSpace L)
    (_ : TopologicalSpace P) (_ : Group.IsPerfect L) (v : Detection.Factor L A)
    (i : P →* L) (a : P →* G) (ci : Continuous i),
    Continuous v.incl ∧ Continuous v.proj ∧ Continuous a ∧
    (letI := v.normal
     Subsingleton (MeasurableMeta ((QuotientGroup.mk' v.incl.range).comp σ))) ∧
    Function.Injective (planeRestriction i ci) ∧
    (∀ x, a x ∈ (S.map ρ).topologicalClosure) ∧ ∀ x, η (a x) = v.incl (i x)

structure ArithmeticLift (ρ : R →* G) (U : OpenSubgroup G) (σ : T →* A)
    (V : OpenSubgroup A) (η : G →* A) where
  F : GroupOf ρ U →* GroupOf σ V
  cont : Continuous F
  over : ∀ x, p σ V (F x) = η (p ρ U x)

namespace ArithmeticLift
variable (w : ArithmeticLift ρ U σ V η)

def onKer : (p ρ U).ker →* (p σ V).ker :=
  (w.F.comp (p ρ U).ker.subtype).codRestrict _ fun x => by
    change p σ V (w.F x.val) = 1
    rw [w.over,MonoidHom.mem_ker.mp x.property,map_one]

theorem continuous_onKer : Continuous w.onKer :=
  (w.cont.comp continuous_subtype_val).subtype_mk _

def pull (f : circleCharacters (GroupOf σ V) (p σ V).ker) :
    circleCharacters (GroupOf ρ U) (p ρ U).ker := by
  refine ⟨f.val ∘ w.onKer,fun x y => ?_,f.property.2.1.comp w.continuous_onKer,fun g x => ?_⟩
  · simp only [Function.comp_apply,map_mul,f.property.1]
  have e : w.onKer (g • x) = w.F g • w.onKer x := by
    apply Subtype.ext
    change w.F (g*x.val*g⁻¹) = w.F g*w.F x.val*(w.F g)⁻¹
    rw [map_mul,map_mul,map_inv]
  simp only [Function.comp_apply,e,f.property.2.2]

variable [T2Space G] [T2Space A] [TotallyDisconnectedSpace A] [SecondCountableTopology A]
    [Group.IsPerfect T]

include w in
theorem survives (cp : IsCompact (U : Set G)) (dense : DenseRange ρ)
    (cv : IsCompact (V : Set A)) (full : DenseRange σ)
    {f : circleCharacters (GroupOf σ V) (p σ V).ker} (ne : f.val ≠ 0)
    {S : Subgroup R} (plane : PlaneIn ρ σ η S) :
    ∃ x ∈ inside ρ U S, f.val (w.onKer x) ≠ 0 := by
  obtain ⟨L,P,_,_,_,_,_,v,i,a,ci,inc,pr,ca,away,moore,sub,eq⟩ := plane
  have := v.normal
  have := cv.locallyCompactSpace_of_mem_nhds_of_group (V.isOpen.mem_nhds V.one_mem)
  have := compact_kernel σ V cv
  have ct : Continuous (p σ V) := projection_continuous _ _
  obtain ⟨onto,op,_⟩ := properties σ V cv full
  obtain ⟨b,h⟩ := cocycle_of_character (ρ := σ) (j σ V) (fun _ => rfl)
    ct op onto (level σ V) (level_open σ V) (compact σ V cv) f
  have no := h.no_plane_splitting (j σ V) (rational_dense _ _) ct ne v inc pr away i ci moore
  obtain ⟨t,c,ht,res⟩ := h
  by_contra! kill
  have rel (x y : GroupOf ρ U) :
      t (w.F x) + t (w.F y) - t (w.F (x*y)) = b.val (η (p ρ U x),η (p ρ U y)) := by
    rw [map_mul,ht,w.over,w.over]
  have van (z : (p ρ U).ker) (hz : z ∈ inside ρ U S) : t (w.F z.val) = 0 :=
    (res (w.onKer z)).trans (kill z hz)
  obtain ⟨u,cu,split⟩ := descend_on_subgroup (properties ρ U cp dense).2.2.isClosedMap
    (S.map (j ρ U)).topologicalClosure (Subgroup.isClosed_topologicalClosure _)
    (t ∘ w.F) (c.comp w.cont) (fun z => b.val (η z.1,η z.2))
    (fun x => by dsimp only; rw [map_one,b.property.2.2.1]) rel van a ca
    (fun x => lift_from_closure cp dense S (sub x))
  apply no u cu
  intro x y
  rw [← eq,← eq]
  exact split x y

end ArithmeticLift
end
end ACSP.Arithmetic.Dihedral
