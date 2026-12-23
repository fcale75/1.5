import ACSP.HurwitzPlaneSplitting

/-! # Commutation with the third plane

Restrict the commutation defect to the line fixed by the linear
changes of the first two variables. Modulo coboundaries on that
line the result is additive in the change of variables. Thus it
vanishes on the copy of SL₂ acting on the first two variables.
-/
namespace ACSP.Hurwitz.Inflation
open ProductCohomology Module
noncomputable section

variable {G L P F k : Type} [Group G] [Group L] [Group P] [Field F] [Field k]

variable {D : Type} [Group D] (ρ : G →* Functions F k ≃ₗ[k] Functions F k)
    (τ : P →* G) (line : Set (Space F))

theorem no_vector_character {V : Type} [AddCommGroup V] [Module k V]
    (no : NoAdd D k) (f : D → V) (h : ∀ x y, f (x*y) = f x + f y) (x : D) : f x = 0 := by
  by_contra nz
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_ne_zero k nz
  exact hl (no (fun y => l (f y)) (by intro a b; rw [h,map_add]) x)

def lineMap : S F k →ₗ[k] (P → line → k) where
  toFun v g x := diff ρ (τ g) v.val x.val
  map_add' v w := by
    funext g x
    change ρ (τ g) (v.val+w.val) x.val - (v.val+w.val) x.val =
      (ρ (τ g) v.val x.val - v.val x.val) + (ρ (τ g) w.val x.val - w.val x.val)
    rw [map_add,Pi.add_apply,Pi.add_apply,sub_add_sub_comm]
  map_smul' a v := by
    funext g x
    change ρ (τ g) (a • v.val) x.val - (a • v.val) x.val =
      a • (ρ (τ g) v.val x.val - v.val x.val)
    rw [map_smul,Pi.smul_apply,Pi.smul_apply,smul_sub]

theorem axis_defect {β : G → G → Functions F k} (h : Two ρ β)
    (mem : ∀ x y, β x y ∈ S F k)
    (lam : D →* G) (no : NoAdd D k)
    (comm : ∀ s g, lam s * τ g = τ g * lam s)
    (fix : ∀ s v x, x ∈ line → ρ (lam s) v x = v x) (s : D) :
    ∃ v ∈ S F k, ∀ g x, x ∈ line → defect β (lam s) (τ g) x = diff ρ (τ g) v x := by
  let T := lineMap ρ τ line
  let q := T.range.mkQ
  let d (r : D) (g : P) (x : line) := defect β (lam r) (τ g) x.val
  have add (r t : D) : q (d (r*t)) = q (d r) + q (d t) := by
    rw [← map_add,← sub_eq_zero,← map_sub]
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    refine ⟨⟨β (lam r) (lam t),mem _ _⟩,?_⟩
    funext g x
    have e := defect_first ρ h (comm r g) (comm t g)
    have p := congrFun (congrArg Neg.neg e) x.val
    rw [neg_neg,neg_sub,Pi.sub_apply,Pi.add_apply,fix _ _ _ x.property] at p
    change diff ρ (τ g) (β (lam r) (lam t)) x.val =
      defect β (lam (r*t)) (τ g) x.val -
        (defect β (lam r) (τ g) x.val + defect β (lam t) (τ g) x.val)
    rw [map_mul]
    exact p.symm
  have z : q (d s) = 0 := no_vector_character no (fun r => q (d r)) add s
  obtain ⟨v,hv⟩ := (Submodule.Quotient.mk_eq_zero T.range).mp z
  exact ⟨v.val,v.property,fun g x hx => congrFun (congrFun hv.symm g) ⟨x,hx⟩⟩

end
end ACSP.Hurwitz.Inflation
