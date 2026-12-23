import ACSP.DihedralGenusOne

/-! # Lifting first cohomology across a sheaf quotient -/
namespace ACSP.Inversion.ProjectivePair.Cech.FirstPull
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Scheme.Modules
noncomputable section
set_option maxHeartbeats 2000000
attribute [local instance] extFirst
variable {k : Type} [Field k] {X : Scheme.{0}}
    (p : X ⟶ Spec (CommRingCat.of k))
    {L M N : X.Modules} {S T : ShortComplex X.Modules}

theorem onto_quotient (ex : S.ShortExact) (van : Subsingleton (sheafCohomology S.X₁ 2)) :
    Function.Surjective (coefficient p S.g) := by
  intro y
  have zero := (forgetGroup p S.X₁ 2).subsingleton_congr.mpr van
  have v : Subsingleton (higherExt S.X₁ 2) := zero
  obtain ⟨x,hx⟩ := Ext.covariant_sequence_exact₃ (wholeObject X).A (additive_exact ex)
    (show higherExt S.X₃ 1 from identify p S.X₃ y) (show 1+1 = 2 from rfl) (v.elim _ _)
  refine ⟨(identify p S.X₂).symm x,(identify p S.X₃).injective ?_⟩
  rw [coefficient_apply]
  exact (congrArg (fun t : higherExt S.X₂ 1 =>
    t.comp (Ext.mk₀ ((additiveSheaf X).map S.g)) (add_zero 1))
    ((identify p S.X₂).apply_symm_apply x)).trans hx

theorem first_of_no_lift (ex : S.ShortExact)
    (miss : ¬ Function.Surjective (onSections p S.g ⊤)) :
    Nontrivial (sheafGroup p S.X₁ 1) := by
  by_contra! h
  apply miss
  intro y
  apply (connecting_zero ex y).mp
  apply (identify p S.X₁).injective
  exact h.elim _ _

theorem coefficient_id (x : space p L) : coefficient p (𝟙 L) x = x := by
  rw [coefficient,Category.id_comp,induced_id]

end
end ACSP.Inversion.ProjectivePair.Cech.FirstPull
