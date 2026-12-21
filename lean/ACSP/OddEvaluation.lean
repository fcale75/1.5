import ACSP.OddPullbacks
import ACSP.EvaluationAction

/-!
# The action on the evaluation sequence from finite pullbacks

The middle term at level j is the preimage of the coherent
classes at that level. Its pullbacks fix the copy of k, hence
induce the required action on the quotient.
-/
namespace ACSP.Inversion
noncomputable section
variable {k N Z Γ : Type} [Field k] [AddCommGroup N] [Module k N]
    [AddCommGroup Z] [Module k Z] [Group Γ]

structure OddEvaluation (E : Evaluation k N Z) (V : OddIndex → Submodule k Z)
    (Δ : Subgroup Γ) (D : Denominators Δ) where
  middle : OddPullbacks (fun j => (V j).comap E.π) D
  rigid : ∀ g a ha j c, middle.pull g a ha j ⟨E.ι c,by
    change E.π (E.ι c) ∈ V j
    rw [E.kill]
    exact (V j).zero_mem⟩ = E.ι c

namespace OddEvaluation

variable {E : Evaluation k N Z} {V : OddIndex → Submodule k Z}
    {Δ : Subgroup Γ} {D : Denominators Δ} (P : OddEvaluation E V Δ D)
    {g : Δ} {a : OddIndex}

theorem fixed (g : Δ) (c : k) : P.middle.action g (E.ι c) = E.ι c := by
  obtain ⟨a,ha⟩ := D.exists_valid g
  obtain ⟨j,hj⟩ := P.middle.cover (E.ι c)
  exact (P.middle.action_eq ha j ⟨_,hj⟩).trans (P.rigid g a ha j c)

theorem quotient (g : Δ) (m n : N) (h : E.π m = E.π n) :
    E.π (P.middle.action g m) = E.π (P.middle.action g n) := by
  have d : m-n ∈ E.ι.range := by
    rw [← E.exact,LinearMap.mem_ker,map_sub,h,sub_self]
  obtain ⟨c,e⟩ := d
  rw [← sub_eq_zero,← map_sub,← map_sub,← e,P.fixed,E.kill]

def linear (g : Δ) : Z →ₗ[k] Z :=
  E.π.comp ((P.middle.action g).toLinearMap.comp (Action.lift E))

theorem over (g : Δ) (x : N) : P.linear g (E.π x) = E.π (P.middle.action g x) :=
  P.quotient g _ _ (Action.lifted E _)

theorem one (x : Z) : P.linear 1 x = x := by
  obtain ⟨m,rfl⟩ := E.surj x
  rw [P.over,map_one]
  rfl

theorem mul (g h : Δ) (x : Z) : P.linear (g*h) x = P.linear g (P.linear h x) := by
  obtain ⟨m,rfl⟩ := E.surj x
  rw [P.over,P.over,P.over,map_mul,LinearEquiv.mul_apply]

def classes : Δ →* Z ≃ₗ[k] Z where
  toFun g :=
    { P.linear g with
      invFun := P.linear g⁻¹
      left_inv x := by change P.linear g⁻¹ (P.linear g x) = x; rw [← P.mul, inv_mul_cancel,P.one]
      right_inv x := by change P.linear g (P.linear g⁻¹ x) = x; rw [← P.mul, mul_inv_cancel,P.one] }
  map_one' := LinearEquiv.ext P.one
  map_mul' g h := LinearEquiv.ext (P.mul g h)

def action : Action E Γ where
  Δ := Δ
  middle := P.middle.action
  classes := P.classes
  rigid := P.fixed
  over g m := (P.over g m).symm

def onLevel (ha : D.valid g a) (j : OddIndex) : V j →ₗ[k] V (a*j) :=
  let l := (Action.lift E).comp (V j).subtype
  let u := l.codRestrict ((V j).comap E.π) (fun z => show E.π (Action.lift E z.val) ∈ V j by
    rw [Action.lifted]
    exact z.property)
  (E.π.comp ((P.middle.pull g a ha j).comp u)).codRestrict (V (a*j))
    (fun z => P.middle.maps g a ha j (u z))

theorem classes_eq (ha : D.valid g a) (j : OddIndex) (z : V j) :
    P.action.classes g z.val = (P.onLevel ha j z).val := by
  have hm : Action.lift E z.val ∈ (V j).comap E.π := by
    change E.π (Action.lift E z.val) ∈ V j
    rw [Action.lifted]
    exact z.property
  exact congrArg E.π (P.middle.action_eq ha j ⟨_,hm⟩)

theorem finite_over (ha : D.valid g a) (j : OddIndex) (x : (V j).comap E.π) :
    E.π (P.middle.pull g a ha j x) = (P.onLevel ha j ⟨E.π x.val,x.property⟩).val := by
  rw [← P.classes_eq,← P.middle.action_eq]
  exact (P.over g x.val).symm

end OddEvaluation
end
end ACSP.Inversion
