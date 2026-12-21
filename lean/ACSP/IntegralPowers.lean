import ACSP.CubicPowerInputs
import Mathlib.AlgebraicGeometry.Geometrically.Integral

/-! # Finite powers of a proper geometrically integral group scheme -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open CartesianMonoidalCategory
noncomputable section
variable {k : Type} [Field k] (E : Over (Spec (CommRingCat.of k))) [GrpObj E]
set_option maxHeartbeats 3200000

theorem proper_scheme_identity (S : Scheme.{0}) : IsProper (𝟙 S) := by
  rw [isProper_iff]
  exact ⟨inferInstance,inferInstance,inferInstance⟩

/-- The product over the field is the group scheme product. -/
theorem integral_powers [GeometricallyIntegral E.hom] [IsProper E.hom] :
    integralPowers E := by
  intro J _
  induction J using Finite.induction_empty_option with
  | of_equiv e ih =>
    obtain ⟨Y,g,pr,integ,p,mon,⟨prod⟩⟩ := ih
    refine ⟨Y,g,pr,integ,fun j => p (e.symm j),fun j => mon _,⟨?_⟩⟩
    refine Fan.IsLimit.mk _ (fun s => Fan.IsLimit.lift prod (fun j => s.proj (e j))) ?_ ?_
    · intro s j
      exact (Fan.IsLimit.fac prod (fun i => s.proj (e i)) (e.symm j)).trans
        (congrArg s.proj (e.apply_symm_apply j))
    intro s f h
    apply Fan.IsLimit.hom_ext prod
    intro i
    rw [Fan.IsLimit.fac]
    change f ≫ p i = _
    have hi : f ≫ p (e.symm (e i)) = s.proj (e i) := h (e i)
    rwa [e.symm_apply_apply] at hi
  | h_empty =>
    refine ⟨𝟙_ _,inferInstance,?_,?_,fun i => PEmpty.elim i,fun i => PEmpty.elim i,⟨?_⟩⟩
    · rw [Over.tensorUnit_hom]
      exact proper_scheme_identity _
    · rw [Over.tensorUnit_left]
      infer_instance
    exact Fan.IsLimit.mk _ (fun s => toUnit s.pt) (fun _ i => PEmpty.elim i)
      (fun _ _ _ => toUnit_unique _ _)
  | @h_option I _ ih =>
    obtain ⟨Y,g,pr,integ,p,mon,⟨prod⟩⟩ := ih
    let q : Option I → (E ⊗ Y ⟶ E)
      | none => fst E Y
      | some i => snd E Y ≫ p i
    refine ⟨E ⊗ Y,inferInstance,?_,?_,q,?_,⟨?_⟩⟩
    · rw [Over.tensorObj_hom]
      infer_instance
    · have : IsLocallyNoetherian Y.left := LocallyOfFiniteType.isLocallyNoetherian Y.hom
      rw [Over.tensorObj_left]
      infer_instance
    · rintro (_|i) <;> simp only [q] <;> infer_instance
    refine Fan.IsLimit.mk _ (fun s => lift (s.proj none)
      (Fan.IsLimit.lift prod fun i => s.proj (some i))) ?_ ?_
    · rintro s (_|i)
      · exact lift_fst _ _
      change _ ≫ snd E Y ≫ p i = _
      rw [← Category.assoc,lift_snd]
      exact Fan.IsLimit.fac prod _ i
    intro s f h
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst]
      exact h none
    rw [lift_snd]
    apply Fan.IsLimit.hom_ext prod
    intro i
    rw [Category.assoc,Fan.IsLimit.fac]
    exact h (some i)

end
end ACSP.Inversion.ProjectivePair.Cech
