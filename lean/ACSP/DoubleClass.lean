import ACSP.InvariantGlobalOrder

/-! # A single class of order two suffices for the lower bound

Only the specified Borel class has to be represented by a continuous
cocycle. Twice this representative is a continuous coboundary, so its
rational splitting lifts to a double extension and extends to the
arithmetic completion.
-/
namespace ACSP.Kernel
open Topology
noncomputable section
variable {R G : Type} [Group R] [Group G] [TopologicalSpace G] (ρ : R →* G)

def HasDoubleClass : Prop :=
  ∃ z : MeasurableMeta ρ, z ≠ 0 ∧ z + z = 0

variable [IsTopologicalGroup G] [SecondCountableTopology G]
    [TotallyDisconnectedSpace G]

theorem continuous_double_class (U : OpenSubgroup G) (cp : IsCompact (U : Set G))
    (existence : HasDoubleClass ρ) :
    ∃ b : splitCocycles ρ, metaClass ρ b ≠ 0 ∧ Nonempty (Twice b) := by
  let : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  have := cp.locallyCompactSpace_of_mem_nhds_of_group (U.isOpen.mem_nhds U.one_mem)
  obtain ⟨z,nz,killed⟩ := existence
  obtain ⟨b,rfl⟩ := QuotientAddGroup.mk'_surjective (borelBoundaries ρ) z
  rw [← map_add] at killed
  obtain ⟨u,mu,twice⟩ := (QuotientAddGroup.eq_zero_iff (N := borelBoundaries ρ) (b+b)).mp killed
  obtain ⟨m,l,r,coc,t,ht⟩ := b.property
  obtain ⟨w,mw,one,c⟩ := regularize U.toSubgroup U.isOpen cp b.val m l coc u mu twice
  have split (x y : R) : (t x - w (ρ x)) + (t y - w (ρ y)) - (t (x*y) - w (ρ (x*y))) =
      adjust b.val w (ρ x,ρ y) := by
    simp only [adjust,map_mul,← ht]
    abel
  let d : splitCocycles ρ := ⟨adjust b.val w,c,by simp [adjust,l,one],by simp [adjust,r,one],
    adjust_cocycle coc w,fun x => t x - w (ρ x),split⟩
  have eq : QuotientAddGroup.mk' (borelBoundaries ρ) b = comparison ρ (metaClass ρ d) := by
    change (↑b : BorelKernel ρ) = ↑(forgetContinuity ρ d)
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    refine ⟨w,mw,fun x y => ?_⟩
    change b.val (x,y) - (b.val (x,y) - _) = _
    rw [sub_sub_cancel]
  refine ⟨d,fun h => nz (eq.trans (by rw [h,map_zero])),?_⟩
  have zero : metaClass ρ (d+d) = 0 := by
    apply comparison_injective ρ
    rw [map_add,map_add,← eq,← map_add,map_zero]
    exact killed
  obtain ⟨v,cv,hv⟩ := (QuotientAddGroup.eq_zero_iff (N := boundaries ρ) (d+d)).mp zero
  exact ⟨⟨v,cv,hv⟩⟩

end
end ACSP.Kernel

namespace ACSP.Arithmetic
open Kernel Topology
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section
variable {R G : Type} [Group R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [TotallyDisconnectedSpace G] [Group.IsPerfect R]
    (ρ : R →* G) (U : OpenSubgroup G) (cp : IsCompact (U : Set G))

include cp in
private theorem split_double (b : splitCocycles ρ) (D : Twice b) :
    ∃ f : GroupOf ρ U → Circle, Continuous f ∧ ∀ x y,
      f x + f y - f (x*y) = b.val (p ρ U x,p ρ U y) := by
  obtain ⟨d,e⟩ := D.rational_lift
  let P := U.toSubgroup.comap (DoubleExtension.proj (D := D))
  have k : IsCompact (P : Set (DoubleExtension D)) := DoubleExtension.compact_over cp
  have sub (x : lattice ρ U) : d x.val ∈ P := by
    change (d x.val).base ∈ U
    rw [e]
    exact x.property
  obtain ⟨F,cF,hF⟩ := extend_lattice ρ U cp d P k sub
  have eq (x : GroupOf ρ U) : (F x).base = p ρ U x := by
    refine congrFun ((rational_dense ρ (cosetAction ρ U)).equalizer
      (DoubleExtension.base_ct.comp cF) (projection_continuous _ _) ?_) x
    funext r
    change (F (j ρ U r)).base = ρ r
    rw [hF,e]
  refine ⟨DoubleExtension.coord ∘ F,DoubleExtension.coord_ct.comp cF,fun x y => ?_⟩
  simp only [Function.comp_apply,map_mul,DoubleExtension.coord_mul,eq,sub_sub_cancel]

include cp in
theorem two_of_double_class [SecondCountableTopology G] (dense : DenseRange ρ)
    (bound : (circleCharacters (GroupOf ρ U) (p ρ U).ker).ncard ∣ 2)
    (existence : HasDoubleClass ρ) :
    (circleCharacters (GroupOf ρ U) (p ρ U).ker).ncard = 2 := by
  refine ((Nat.dvd_prime Nat.prime_two).mp bound).resolve_left ?_
  intro one
  rw [← Nat.card_coe_set_eq] at one
  obtain ⟨b,nz,⟨D⟩⟩ := continuous_double_class ρ U cp existence
  obtain ⟨t,c,h⟩ := split_double ρ U cp b D
  obtain ⟨f,hf⟩ := character_of_splitting (p ρ U) b t c h
  have hf0 : f = ⟨0,zero_circle⟩ := (Nat.card_eq_one_iff_unique.mp one).1.elim _ _
  rw [hf0] at hf
  have hz : Transgressed (p ρ U) ⟨0,zero_circle⟩ (0 : splitCocycles ρ) :=
    ⟨0,continuous_const,by simp,fun _ => rfl⟩
  obtain ⟨sur,op,_⟩ := properties ρ U cp dense
  exact nz ((hf.unique (op.isQuotientMap (projection_continuous _ _) sur) hz).trans (map_zero _))

include cp in
theorem double_class_of_two [SecondCountableTopology G] (dense : DenseRange ρ)
    (two : (circleCharacters (GroupOf ρ U) (p ρ U).ker).ncard = 2) :
    HasDoubleClass ρ := by
  let : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  have := cp.locallyCompactSpace_of_mem_nhds_of_group (U.isOpen.mem_nhds U.one_mem)
  have := compact_kernel ρ U cp
  have ct : Continuous (p ρ U) := projection_continuous _ _
  obtain ⟨sur,op,_⟩ := properties ρ U cp dense
  obtain ⟨f,hf,nf,_⟩ := other_character two
  let a : circleGroup (GroupOf ρ U) (p ρ U).ker := ⟨f,hf⟩
  rw [← Nat.card_coe_set_eq] at two
  have kill : a + a = 0 := killed_by_two (M := circleGroup (GroupOf ρ U) (p ρ U).ker) two a
  obtain ⟨b,hb⟩ := cocycle_of_character (ρ := ρ) (j ρ U) (fun _ => rfl)
    ct op sur (level ρ U) (level_open ρ U) (compact ρ U cp) a
  have hz : Transgressed (p ρ U) ⟨0,zero_circle⟩ (0 : splitCocycles ρ) :=
    ⟨0,continuous_const,by simp,fun _ => rfl⟩
  refine ⟨Kernel.comparison ρ (metaClass ρ b),?_,?_⟩
  · intro zero
    have eq : metaClass ρ b = metaClass ρ 0 := comparison_injective ρ
      (by rw [map_zero,map_zero,zero])
    obtain ⟨χ,hχ,res⟩ := Transgressed.fiber ct hb hz eq
    apply nf
    funext x
    have val : f x - 0 = (χ x.val).toAdd := res x
    rw [sub_zero,perfect_completion (j ρ U) (rational_dense _ _) χ hχ] at val
    exact val
  have h := Transgressed.add (f := a) (g := a) hb hb
  rw [kill] at h
  have eq := h.unique (op.isQuotientMap ct sur) hz
  rw [← map_add,← map_add,eq,map_zero,map_zero]

end
end ACSP.Arithmetic
