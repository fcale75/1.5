import ACSP.EvaluationPullback

/-! # Recovering the action on the second factor by evaluation on one product -/
namespace ACSP.Inversion
noncomputable section
variable {k N Z U W Y Γ : Type} [Field k] [Group Γ]
    [AddCommGroup N] [Module k N] [AddCommGroup Z] [Module k Z]
    [AddCommGroup U] [Module k U] [AddCommGroup W] [Module k W]
    {E : Evaluation k N Z} {A : Action E Γ} {r : A.Δ}
    {E' : Evaluation k U W} {t : U →ₗ[k] U}
    {V : Cover k} {Q : V.Square}

namespace Pull
variable (R : Pull E E' (A.middle r).toLinearMap t) (J : Pull Q.seq E' V.onIdeal t)

include R in
theorem same_projection (z w : U) (h : E'.π z = E'.π w) :
    E'.π (t z) = E'.π (t w) := by
  have mem : z-w ∈ E'.π.ker := by rw [LinearMap.mem_ker,map_sub,h,sub_self]
  rw [E'.exact] at mem
  obtain ⟨c,hc⟩ := mem
  have fixed : t (E'.ι c) = E'.ι c := by
    rw [← R.base,← R.comm]
    exact congrArg R.middle (A.rigid r c)
  rw [← sub_eq_zero,← map_sub,← map_sub,← hc,fixed,E'.kill]

theorem reflection (prod : V.H → Y → Z)
    (stable : ∀ z, ∃ w, ∀ y, A.classes r (prod z y) = prod w y)
    (inj : Function.Injective J.classes)
    (y₀ : Y) (ev : ∀ z, R.classes (prod z y₀) = J.classes z)
    (m : V.idealH) (y : Y) :
    A.classes r (prod (Q.seq.π m) y) = prod (Q.seq.π (V.onIdeal m)) y := by
  obtain ⟨w,hw⟩ := stable (Q.seq.π m)
  obtain ⟨x,hx⟩ := E.surj (prod (Q.seq.π m) y₀)
  have h : E'.π (R.middle x) = E'.π (J.middle m) := by
    rw [R.over,J.over,hx,ev]
  have e : w = Q.seq.π (V.onIdeal m) := by
    apply inj
    rw [← ev w,← hw,← hx,← A.over,← R.over,← J.over,J.comm]
    exact (congrArg E'.π (R.comm x)).trans (R.same_projection _ _ h)
  rw [hw,e]

end Pull
end
end ACSP.Inversion

