import ACSP.SingularContraction

/-! # Recovering a cocycle on the component labels

Choose a primitive of the pulled back cocycle upstairs. Its change
under a deck transformation is constant on each component. Changing
the primitive adds a coboundary on the labels.
-/
namespace ACSP.Picard.Singular.Components
open scoped unitInterval
noncomputable section

variable {Γ E Y X k : Type} [Group Γ] [TopologicalSpace E] [TopologicalSpace Y]
    [MulAction Γ E] [MulAction Γ X] [Field k] (D : Components Γ E Y X)

theorem class_of_primitive (w : cocycles Y k) (u : E → k)
    (prim : ∀ p : C(I,E), w.val ⟨D.p ∘ p,D.quotient.toIsQuotientMap.continuous.comp p.continuous⟩ =
      u (p 1) - u (p 0)) :
    ∃ c : actionCycles Γ X k, D.classOf k c = (boundary Y k).range.mkQ w := by
  let _ : ContinuousConstSMul Γ E := D.quotient.toContinuousConstSMul
  let r := Function.surjInv D.onto
  have section_eq (x : X) : D.label (r x) = x := Function.surjInv_eq _ _
  let a := fun (g : Γ) (x : X) => u (g • r x) - u (r x)
  have delta (g : Γ) (e : E) : a g (D.label e) = u (g • e) - u e := by
    obtain ⟨p⟩ := (D.component (r (D.label e)) e).mp (section_eq _)
    let v : C(I,E) := ⟨fun i => g • p i,p.continuous.const_smul g⟩
    have eq : D.p ∘ v = D.p ∘ p.toContinuousMap :=
      funext fun i => D.quotient.map_smul g
    have h := (prim p.toContinuousMap).symm.trans
      ((congrArg w.val (ContinuousMap.ext (congrFun eq.symm))).trans (prim v))
    change u (p 1) - u (p 0) = u (g • p 1) - u (g • p 0) at h
    rw [p.source,p.target] at h
    unfold a
    linear_combination h
  have ha : a ∈ actionCycles Γ X k := by
    intro g h x
    rw [← section_eq x,← D.act,delta,delta,delta,mul_smul]
    abel
  let c : actionCycles Γ X k := ⟨a,ha⟩
  let b := fun y => u (D.sectionOf y)
  have formula (e : E) : D.potential k c e = u e - b (D.p e) := by
    change a (D.move e) (D.label (D.sectionOf (D.p e))) = _
    rw [delta,show D.move e • D.sectionOf (D.p e) = e from (D.translate e).choose_spec]
  refine ⟨c,?_⟩
  change (boundary Y k).range.mkQ (D.descend k c) = _
  rw [← sub_eq_zero,← map_sub]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  refine ⟨-b,Subtype.ext ?_⟩
  funext p
  have eq : w.val p = u (D.lift p 1) - u (D.lift p 0) := by
    exact (congrArg w.val (ContinuousMap.ext (congrFun (D.lift_eq p).symm))).trans
      (prim (D.lift p))
  change -b (p 1) - -b (p 0) = D.value k (D.potential k c) p - w.val p
  rw [(D.stable c).compute p (D.lift p) (D.lift_eq p),formula,formula,eq,
    show D.p (D.lift p 1) = p 1 from congrFun (D.lift_eq p) 1,
    show D.p (D.lift p 0) = p 0 from congrFun (D.lift_eq p) 0]
  abel

end
end ACSP.Picard.Singular.Components
