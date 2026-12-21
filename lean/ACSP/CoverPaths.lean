import ACSP.SingularOne

/-!
# Descent from a covering space in degree one

Take a function on the covering space. If its difference under each
deck transformation is constant on path components, its coboundary
descends to a singular cocycle on the base.
-/
namespace ACSP.Picard.Singular
open scoped unitInterval
noncomputable section

variable {Γ E Y X k : Type} [Group Γ] [TopologicalSpace E] [TopologicalSpace Y]
    [MulAction Γ E] [Field k]

structure Cover (Γ E Y : Type) [Group Γ] [TopologicalSpace E] [TopologicalSpace Y]
    [MulAction Γ E] where
  p : E → Y
  quotient : IsQuotientCoveringMap p Γ

namespace Cover
variable (C : Cover Γ E Y)

theorem covering : IsCoveringMap C.p := C.quotient.isCoveringMap

def sectionOf : Y → E := Function.surjInv C.quotient.toIsQuotientMap.surjective

theorem section_apply (y : Y) : C.p (C.sectionOf y) = y := Function.surjInv_eq _ _

theorem translate (e : E) : ∃ g : Γ, g • C.sectionOf (C.p e) = e :=
  C.quotient.apply_eq_iff_mem_orbit.mp (C.section_apply _).symm

def lift (f : C(I,Y)) : C(I,E) :=
  C.covering.liftPath f (C.sectionOf (f 0)) (C.section_apply _).symm

theorem lift_eq (f : C(I,Y)) : C.p ∘ C.lift f = f :=
  C.covering.liftPath_lifts _ _ _

def value (k : Type) [Field k] : (E → k) →ₗ[k] (C(I,Y) → k) where
  toFun w f := w (C.lift f 1) - w (C.lift f 0)
  map_add' u w := by funext f; exact add_sub_add_comm _ _ _ _
  map_smul' r w := by funext f; exact (smul_sub r _ _).symm

def Stable (_C : Cover Γ E Y) (w : E → k) : Prop :=
  ∀ (g : Γ) (v : C(I,E)), w (g • v 1) - w (g • v 0) = w (v 1) - w (v 0)

variable {C} {w : E → k} (h : C.Stable w)

include h in
theorem Stable.compute (f : C(I,Y)) (v : C(I,E)) (hv : C.p ∘ v = f) :
    C.value k w f = w (v 1) - w (v 0) := by
  have e : C.p (C.lift f 0) = C.p (v 0) := congrFun ((C.lift_eq f).trans hv.symm) 0
  obtain ⟨g,hg⟩ := C.quotient.apply_eq_iff_mem_orbit.mp e
  let _ : ContinuousConstSMul Γ E := C.quotient.toContinuousConstSMul
  have eq : ⇑(C.lift f) = fun t => g • v t :=
    C.covering.eq_of_comp_eq (C.lift f).continuous (v.continuous.const_smul g)
      ((C.lift_eq f).trans (hv.symm.trans (funext fun t => (C.quotient.map_smul g).symm)))
      0 hg.symm
  change w (C.lift f 1) - w (C.lift f 0) = _
  rw [eq]
  exact h _ _

include h in
theorem Stable.cocycle : C.value k w ∈ cocycles Y k := by
  intro s
  obtain ⟨v,⟨_,hv⟩,_⟩ := C.covering.existsUnique_continuousMap_lifts s v₀
    (C.sectionOf (s v₀)) (C.section_apply _)
  have edge (e : C(I,triangle)) :
      C.value k w (s.comp e) = w (v (e 1)) - w (v (e 0)) :=
    h.compute _ (v.comp e) (funext fun t => congrFun hv (e t))
  rw [edge,edge,edge,e₁₂_zero,e₁₂_one]
  change w (v v₁) - w (v v₀) + (w (v v₂) - w (v v₁)) = w (v v₂) - w (v v₀)
  abel

end Cover
end
end ACSP.Picard.Singular
