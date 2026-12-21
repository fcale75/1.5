import ACSP.FiniteCoverCharacters

/-! # Pullback through the fundamental groups of finite covers

The map on the profinite groups is forced by its effect on loops.
Precomposition on characters therefore agrees with singular pullback. -/
namespace ACSP.Picard.Singular
open scoped unitInterval
noncomputable section
variable {X Y k : Type} [TopologicalSpace X] [TopologicalSpace Y] [Field k]
    {x y z : X}
local notation "Q" => Path.Homotopic.Quotient
open Path.Homotopic.Quotient
open Levels

namespace CoverGroups
variable (P : CoverGroups X) (R : CoverGroups Y) (f : C(X,Y))

def induced (x : X) : P.π x →* R.π (f x) :=
  (hatMap ((R.includeLoop (f x)).comp (FundamentalGroup.map f x))).comp
    (completionEquiv (P.includeLoop x) (P.dense x) (P.detect x)).symm.toMulEquiv.toMonoidHom

theorem continuous_induced (x : X) : Continuous (P.induced R f x) :=
  (hatMap_continuous ((R.includeLoop (f x)).comp (FundamentalGroup.map f x))).comp
    (completionEquiv (P.includeLoop x) (P.dense x) (P.detect x)).symm.continuous

theorem induced_loop (x : X) (p : FundamentalGroup X x) :
    P.induced R f x (P.includeLoop x p) = R.includeLoop (f x) (FundamentalGroup.map f x p) := by
  let e := completionEquiv (P.includeLoop x) (P.dense x) (P.detect x)
  have eq : e (inclusion _ p) = P.includeLoop x p := hatMap_apply _ _
  change hatMap ((R.includeLoop (f x)).comp (FundamentalGroup.map f x)) (e.symm (P.includeLoop x p)) = _
  rw [← eq,e.symm_apply_apply,hatMap_apply]
  rfl

theorem induced_unique (x : X) (g : P.π x →* R.π (f x)) (ct : Continuous g)
    (h : ∀ p, g (P.includeLoop x p) = R.includeLoop (f x) (FundamentalGroup.map f x p)) :
    g = P.induced R f x := by
  ext u
  exact (P.dense x).induction_on (p := fun a => g a = P.induced R f x a) u
    (isClosed_eq ct (P.continuous_induced R f x)) fun p => (h p).trans (P.induced_loop R f x p).symm

variable [Finite k]

theorem on_loop (u : H1 X k) (x : X) (p : FundamentalGroup X x) :
    (P.comparison k u).val x (P.includeLoop x p) = (loops X k u).val x p := by
  let e := LinearEquiv.ofBijective (P.restrictLoops k)
    ⟨fun _ _ => P.unique_extension,P.restrict_onto⟩
  exact congrFun (congrFun (congrArg Subtype.val (e.apply_symm_apply (fundamentalCharacters X k u))) x) p

theorem compare_pull (u : H1 Y k) (x : X) (g : P.π x) :
    (P.comparison k (pullback f k u)).val x g =
      (R.comparison k u).val (f x) (P.induced R f x g) := by
  let a := (P.comparison k (pullback f k u)).val x
  let b := (R.comparison k u).val (f x) ∘ P.induced R f x
  have la : IsLocallyConstant a := (P.comparison k (pullback f k u)).property.1 x
  have lb : IsLocallyConstant b :=
    ((R.comparison k u).property.1 (f x)).comp_continuous (P.continuous_induced R f x)
  apply sub_eq_zero.mp
  apply (P.dense x).induction_on (p := fun v => (a - b) v = 0) g ((la.sub lb).isClosed_fiber 0)
  intro p
  apply sub_eq_zero.mpr
  unfold a b
  rw [Function.comp_apply,induced_loop,on_loop,on_loop,loops_natural]

end CoverGroups
end
end ACSP.Picard.Singular
