import ACSP.QuadraticSplitField

/-! # Conjugation on the field of the interchange character -/
namespace ACSP.TwoLines
open NumberField IsDedekindDomain HeightOneSpectrum Auxiliary Arithmetic FiniteIdeles
noncomputable section
variable {F : Type} [Field F] [NumberField F] {ε : Quadratic (Galois F)}
    {C : FrobeniusPlaces F} {v : HeightOneSpectrum (𝓞 F)}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "E" => IntermediateField.fixedField ε.ker
local notation "K" => v.adicCompletion F
local notation "Ω" => AlgebraicClosure (v.adicCompletion F)


namespace Quadratic

theorem nontrivial {a : Fˣ} (root : RootCharacter ε a)
    (τ : F →+* ℝ) (negative : τ a.val < 0) : ∃ g, ε g ≠ 1 := by
  obtain ⟨x,sq,fix⟩ := root
  by_contra! all
  have h : x ∈ Set.range (algebraMap F (AlgebraicClosure F)) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro g
    exact (fix g).mp (all g)
  obtain ⟨y,rfl⟩ := h
  rw [← map_pow] at sq
  have e := (algebraMap F (AlgebraicClosure F)).injective sq
  rw [← e,map_pow] at negative
  exact (sq_nonneg _).not_gt negative

theorem swap (lc : IsLocallyConstant ε) {g : Galois F} (outside : ε g ≠ 1) :
    ∃ σ : (E) ≃+* (E), (∀ x, (σ x).val = g x.val) ∧
      (∀ a, σ (algebraMap F (E) a) = algebraMap F (E) a) ∧ ∃ x, σ x ≠ x := by
  have stable (u : Galois F) (x : E) : u x.val ∈ E := by
    apply (IntermediateField.mem_fixedField_iff _ _).mpr
    intro h hh
    have a := (IntermediateField.mem_fixedField_iff _ _).mp x.property (u⁻¹ * h * u)
      (by rw [MonoidHom.mem_ker,map_mul,map_mul,map_inv,MonoidHom.mem_ker.mp hh,mul_one,inv_mul_cancel])
    simpa only [← AlgEquiv.mul_apply,← mul_assoc,mul_inv_cancel,one_mul] using congrArg u a
  let σ : (E) ≃+* (E) :=
    { toFun := fun x => ⟨_,stable g x⟩
      invFun := fun x => ⟨_,stable g⁻¹ x⟩
      left_inv := fun x => Subtype.ext (g.symm_apply_apply x.val)
      right_inv := fun x => Subtype.ext (g.apply_symm_apply x.val)
      map_mul' := fun x y => Subtype.ext (map_mul g _ _)
      map_add' := fun x y => Subtype.ext (map_add g _ _) }
  refine ⟨σ,fun _ => rfl,fun a => Subtype.ext (g.commutes a),?_⟩
  let H : ClosedSubgroup (Galois F) := ⟨ε.ker,lc.isClosed_fiber 1⟩
  have no : g ∉ (E).fixingSubgroup := by
    rw [InfiniteGalois.fixingSubgroup_fixedField H]
    exact outside
  rw [IntermediateField.mem_fixingSubgroup_iff] at no
  push Not at no
  obtain ⟨x,hx,h⟩ := no
  exact ⟨⟨x,hx⟩,fun e => h (congrArg Subtype.val e)⟩

end Quadratic
end
end ACSP.TwoLines
