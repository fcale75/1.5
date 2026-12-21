import ACSP.HeckeSimplexFiber

/-! # The two legs are covering maps even for noncompact quotients

Use a small open slice in one copy of the symmetric domain. The
upstairs branches over it are the discrete labels above that copy. -/
namespace ACSP.Picard.Sim.Ball
open Singular Labels CosetInduction Filter LocalLevel PullSystem.Descent
noncomputable section
variable {Γ I X D k : Type} [Group Γ] [MulAction Γ X] [TopologicalSpace D]
    [MulAction Γ D] [Field k] {t : ℕ} [Fact t.Prime] {τ : Γ →* GroupAt ℚ_[t] I}
    {q : ℕ} [Fintype I]
local notation "G" => GroupAt ℚ_[t] I
local notation "K" => fullLevel t I q
variable {a : GroupAt ℚ_[t] I}
open Copies
set_option maxHeartbeats 1100000

namespace Correspondence
variable {Z : Type} [TopologicalSpace Z]
local notation "E" => Mark τ X q a × D
local notation "Y" => Base τ X D q
local notation "W" => Middle τ X D q a
variable [T2Space D] [LocallyCompactSpace D] [ContinuousConstSMul Γ D]
    [ProperlyDiscontinuousSMul Γ (Copies τ X D q)] [IsCancelSMul Γ (Copies τ X D q)]

theorem leg_covering {b : G} (h : (intersection q a).allows (LocalLevel.principal t I q) b) :
    IsCoveringMap (leg (τ := τ) (X := X) (D := D) h) := by
  let π := Quotient.mk (MulAction.orbitRel Γ (Copies τ X D q))
  let π' := Quotient.mk (MulAction.orbitRel Γ (E))
  let f : C(W,Y) := leg h
  let r : Mark τ X q a → Labels τ X q := projectLabel h
  intro y
  obtain ⟨⟨l,d⟩,rfl⟩ := Quotient.exists_rep y
  obtain ⟨O,op,mem,inj⟩ := quotient_cover.isCoveringMap.isLocalHomeomorph.isLocallyInjective
    (l,d)
  let V := (fun v : D => (l,v)) ⁻¹' O
  have ov : IsOpen V := op.preimage (continuous_const.prodMk continuous_id)
  let c : V → (Y) := fun v => π (l,v.val)
  have cc : Continuous c := continuous_quotient_mk'.comp (continuous_const.prodMk continuous_subtype_val)
  have oc : IsOpenMap c := by
    have om : IsOpenMap (fun v : D => (l,v)) := by
      intro S os
      have eq : (fun v : D => (l,v)) '' S = ({l} : Set (Labels τ X q)) ×ˢ S := by
        ext ⟨m,v⟩
        simp [eq_comm,and_comm]
      rw [eq]
      exact (isOpen_discrete _).prod os
    exact quotient_cover.isCoveringMap.isOpenMap.comp (om.comp ov.isOpenMap_subtype_val)
  have ic : Function.Injective c := fun v w e =>
    Subtype.ext (congrArg Prod.snd (inj v.property w.property e))
  let U := Set.range c
  have ou : IsOpen U := oc.isOpen_range
  let j : V ≃ₜ U := (Equiv.ofInjective c ic).toHomeomorphOfContinuousOpen
    cc.rangeFactorization (oc.codRestrict fun v => Set.mem_range_self v)
  let F := {m : Mark τ X q a // r m = l}
  let u : F × V → (W) := fun z => π' (z.1.val,z.2.val)
  have cu : Continuous u := continuous_quotient_mk'.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
  have pure : IsOpenMap (fun m : F => m.val) := fun _ _ => isOpen_discrete _
  have ou' : IsOpenMap u := middle_cover.isCoveringMap.isOpenMap.comp
    (pure.prodMap ov.isOpenMap_subtype_val)
  have val (z : F × V) : f (u z) = c z.2 := by
    change π (r z.1.val,z.2.val) = π (l,z.2.val)
    rw [z.1.property]
  have into (z : F × V) : u z ∈ f ⁻¹' U := ⟨z.2,(val z).symm⟩
  let w := Set.codRestrict u (f ⁻¹' U) into
  have bij : Function.Bijective w := by
    constructor
    · intro x z e
      have same : u x = u z := congrArg Subtype.val e
      have ve := ic ((val x).symm.trans ((congrArg f same).trans (val z)))
      obtain ⟨γ,hγ⟩ := MulAction.orbitRel_apply.mp (Quotient.exact same)
      have act := congrArg (project h) hγ
      rw [project_act] at act
      change γ • (r z.1.val,z.2.val) = (r x.1.val,x.2.val) at act
      rw [z.1.property,x.1.property,ve] at act
      have one := isCancelSMul_iff_eq_one_of_smul_eq.mp (by infer_instance) γ (l,z.2.val) act
      change γ • (z.1.val,z.2.val) = (x.1.val,x.2.val) at hγ
      rw [one,one_smul] at hγ
      exact Prod.ext (Subtype.ext (congrArg Prod.fst hγ.symm)) ve
    rintro ⟨p,hp⟩
    obtain ⟨m,rfl⟩ := Quotient.exists_rep p
    obtain ⟨v,ev⟩ := (show f (π' m) ∈ Set.range c from hp)
    obtain ⟨γ,hγ⟩ := MulAction.orbitRel_apply.mp (Quotient.exact ev)
    have eq : project h (γ • m) = (l,v.val) := (project_act h γ m).trans hγ
    refine ⟨(⟨(γ • m).1,congrArg Prod.fst eq⟩,v),Subtype.ext ?_⟩
    apply Quotient.sound
    have ev : (γ • m).2 = v.val := congrArg Prod.snd eq
    exact MulAction.orbitRel_apply.mpr ⟨γ,Prod.ext rfl ev⟩
  let e := (Equiv.ofBijective w bij).toHomeomorphOfContinuousOpen
    (cu.subtype_mk into) (ou'.codRestrict into)
  let H := e.symm.trans ((Homeomorph.prodComm F V).trans (j.prodCongr (Homeomorph.refl F)))
  apply IsEvenlyCovered.to_isEvenlyCovered_preimage (I := F)
  refine ⟨inferInstance,U,⟨⟨d,mem⟩,rfl⟩,ou,ou.preimage f.continuous,H,?_⟩
  intro z
  obtain ⟨x,rfl⟩ := e.surjective z
  change c (e.symm (e x)).2 = f (u x)
  rw [e.symm_apply_apply,val]

theorem first_covering (a : G) :
    IsCoveringMap (first (τ := τ) (X := X) (D := D) q a) :=
  leg_covering (LocalLevel.refine (left_leg q a))

theorem second_covering (a : G) :
    IsCoveringMap (second (τ := τ) (X := X) (D := D) q a) := leg_covering (right_leg q a)

local instance : ContractibleSpace (↥unitInterval) :=
  (convex_Icc (0:ℝ) 1).contractibleSpace ⟨0,unitInterval.zero_mem⟩

local instance : LocallyPathConnectedSpace (↥unitInterval) :=
  Convex.locallyPathConnectedSpace _ (convex_Icc (0:ℝ) 1)


theorem first_degree (a : G) (y : Y) :
    let B := (first (τ := τ) (X := X) (D := D) q a) ⁻¹' {y}
    Finite B ∧ Nat.card B = (intersection q a).group.relIndex (K) := by
  intro B
  let s := ContinuousMap.const unitInterval y
  let e : Lifts q a s → B := fun u => ⟨u.val 0,DFunLike.congr_fun u.property 0⟩
  have bij : Function.Bijective e := by
    constructor
    · intro u v h
      apply Subtype.ext
      apply DFunLike.coe_injective
      exact (first_covering a).eq_of_comp_eq u.val.continuous v.val.continuous
        (congrArg DFunLike.coe (u.property.trans v.property.symm)) 0 (congrArg Subtype.val h)
    rintro ⟨x,hx⟩
    refine ⟨⟨ContinuousMap.const unitInterval x,ContinuousMap.ext fun _ => ?_⟩,rfl⟩
    exact hx
  obtain ⟨fin,card⟩ := lift_count (a := a) s
  exact ⟨Finite.of_surjective _ bij.2,(Nat.card_congr (Equiv.ofBijective e bij)).symm.trans card⟩

end Correspondence
end
end ACSP.Picard.Sim.Ball
