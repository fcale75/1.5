import ACSP.CechAcyclicShift

/-! # Induction on an affine open by pairs of principal opens

The elements f on whose D(f) the assertion holds form an ideal.
For addition, cover D(f+g) by the restrictions of D(f) and D(g).
This avoids a separate argument for higher Čech degrees. -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace
open TopCat Opposite TopCat.Presheaf
noncomputable section
variable {X : Scheme.{0}} {U V W : X.Opens}

theorem affine_pair_induction (aff : IsAffineOpen U) (P : X.Opens → Prop)
    (empty : P ⊥) (down : ∀ {V W}, W ≤ V → P V → P W)
    (pair : ∀ (V : X.Opens), IsAffineOpen V → ∀ f g : Γ(X,V),
      V ≤ X.basicOpen f ⊔ X.basicOpen g → P (X.basicOpen f) → P (X.basicOpen g) → P V)
    (loc : ∀ x ∈ U, ∃ V : X.Opens, x ∈ V ∧ P V) : P U := by
  let J : Ideal Γ(X,U) := {
    carrier := {f | P (X.basicOpen f)}
    zero_mem' := by change P (X.basicOpen (0 : Γ(X,U))); rwa [X.basicOpen_zero]
    smul_mem' := by
      intro a b hb
      change P (X.basicOpen (a*b))
      rw [X.basicOpen_mul]
      exact down inf_le_right hb
    add_mem' := by
      intro f g hf hg
      let A := X.basicOpen (f+g)
      let r := X.presheaf.map (homOfLE (X.basicOpen_le (f+g))).op
      refine pair A (aff.basicOpen _) (r f) (r g) ?_ ?_ ?_
      · unfold r
        rw [Scheme.basicOpen_res,Scheme.basicOpen_res,← inf_sup_left]
        exact le_inf le_rfl (X.basicOpen_add_le f g)
      · exact down (X.basicOpen_restrict _ _) hf
      · exact down (X.basicOpen_restrict _ _) hg }
  have h : Ideal.span (J : Set Γ(X,U)) = ⊤ := by
    apply aff.self_le_iSup_basicOpen_iff.mp
    intro x hx
    obtain ⟨V,hv,pv⟩ := loc x hx
    obtain ⟨f,le,mem⟩ := aff.exists_basicOpen_le (V := V) ⟨x,hv⟩ hx
    exact Opens.mem_iSup.mpr ⟨⟨f,down le pv⟩,mem⟩
  have one : P (X.basicOpen (1 : Γ(X,U))) := by
    change (1 : Γ(X,U)) ∈ J
    rw [Ideal.span_eq] at h
    rw [h]
    exact Submodule.mem_top
  rwa [X.basicOpen_one] at one

end
end ACSP.Inversion.ProjectivePair.Cech

