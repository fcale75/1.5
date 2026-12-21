import ACSP.TwiceOnLine
import ACSP.SheafConstant

/-! # Normalization of an isomorphism with the inverse translate -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped TensorProduct
noncomputable section
variable {X : Scheme.{0}} {L M N : X.Modules} {U V W : X.Opens}
variable {s : X ⟶ X} {k : Type} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)}
    {e : Spec (CommRingCat.of k) ⟶ X}
    (α : L ⟶ (Scheme.Modules.pushforward s).obj L)
    (inv : s ≫ s = 𝟙 X)

theorem symmetry_scalar [AlgebraicGeometry.IsIntegral X] [UniversallyClosed p] [IsIso α]
    (rat : e ≫ p = 𝟙 _) (line : LineBundle L) :
    ∃ c : k, c ≠ 0 ∧ ∀ U : X.Opens, ∀ x : Γ(L,U),
      pullSection α (twiceLE inv U) (α.app U x) = scalars p U c • x := by
  obtain ⟨f,hf⟩ := line.scalar (twiceMap α inv)
  obtain ⟨c,hc⟩ := global_constant rat f
  have act (U : X.Opens) (x : Γ(L,U)) :
      (twiceMap α inv).app U x = scalars p U c • x := by rw [hf,hc]
  refine ⟨c,?_,act⟩
  intro z
  obtain ⟨U,hu,t,gen,_⟩ := line (origin e)
  have : Nonempty U := ⟨⟨origin e,hu⟩⟩
  have zero : t = 0 := twice_injective α inv U (by rw [act,z,map_zero,zero_smul,map_zero])
  exact one_ne_zero (gen.1 (show (1 : Γ(X,U)) • t = (0 : Γ(X,U)) • t by rw [zero,smul_zero,smul_zero]))

theorem scaled_app (p : X ⟶ Spec (CommRingCat.of k)) (c : k) (U : X.Opens) (x : Γ(L,U)) :
    (scalarMap p L c ≫ α).app U x = α.app U (scalars p U c • x) := rfl

theorem normalize_twice (over : s ≫ p = p) (b : k) (U : X.Opens) (x : Γ(L,U)) :
    let β := scalarMap p L b ≫ α
    pullSection β (twiceLE inv U) (β.app U x) =
      scalars p U (b^2) • pullSection α (twiceLE inv U) (α.app U x) := by
  have scalar (y : Γ(L,s ⁻¹ᵁ U)) : pullSection α (twiceLE inv U) (scalars p (s ⁻¹ᵁ U) b • y) =
      scalars p U b • pullSection α (twiceLE inv U) y := by
    rw [pull_smul]
    have eq : s.appLE (s ⁻¹ᵁ U) U (twiceLE inv U) (scalars p (s ⁻¹ᵁ U) b) = scalars p U b := by
      rw [Scheme.Hom.appLE]
      change X.presheaf.map (homOfLE (twiceLE inv U)).op (s.app (s ⁻¹ᵁ U) (scalars p (s ⁻¹ᵁ U) b)) = _
      rw [scalar_pull p over,scalar_res]
    rw [eq]
  dsimp only
  rw [scaled_app,α.app_smul]
  change pullSection α (twiceLE inv U)
    (scalars p (s ⁻¹ᵁ U) b • s.app U (scalars p U b) • (show Γ(L,s ⁻¹ᵁ U) from α.app U x)) = _
  erw [scalar_pull p over,scalar,scalar,smul_smul,map_pow,pow_two]

theorem normalize_symmetry [AlgebraicGeometry.IsIntegral X] [UniversallyClosed p] [IsIso α]
    [IsAlgClosed k] (rat : e ≫ p = 𝟙 _) (over : s ≫ p = p) (line : LineBundle L) :
    ∃ b : k, Linearized (scalarMap p L b ≫ α) inv := by
  obtain ⟨c,nz,h⟩ := symmetry_scalar α inv rat line
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq c⁻¹ (by decide : 0 < 2)
  refine ⟨b,fun U x => ?_⟩
  rw [normalize_twice α inv over b U x,h U x,smul_smul,← map_mul,hb,inv_mul_cancel₀ nz,map_one,one_smul]

end
end ACSP.Inversion.ProjectivePair.Cech
