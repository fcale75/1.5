import ACSP.DihedralFirstFunctor

/-! # Comparing the boundary for restriction to a divisor with evaluation at a point -/
namespace ACSP.Inversion.ProjectivePair.Cech.FirstPull
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Scheme.Modules
noncomputable section
set_option maxHeartbeats 2000000
attribute [local instance] extFirst
variable {k : Type} [Field k] {X : Scheme.{0}}
    (p : X ⟶ Spec (CommRingCat.of k))
    {L M N : X.Modules} {S T : ShortComplex X.Modules}

theorem coefficient_comp (u : L ⟶ M) (v : M ⟶ N) (x : space p L) :
    coefficient p (u ≫ v) x = coefficient p v (coefficient p u x) := by
  apply (identify p N).injective
  rw [coefficient_apply,coefficient_apply,coefficient_apply,
    Ext.comp_assoc_of_second_deg_zero,Ext.mk₀_comp_mk₀,Functor.map_comp]

theorem boundary_square (e : S.ShortExact) (d : T.ShortExact) (a : S ⟶ T)
    (x : Sections p S.X₃ ⊤) :
    coefficient p a.τ₁ (connecting p e x) = connecting p d (onSections p a.τ₃ ⊤ x) := by
  let w : S ⟶ T.map (pushforward (𝟙 X)) := {
    τ₁ := a.τ₁ ≫ (pushforwardId X).inv.app T.X₁
    τ₂ := a.τ₂ ≫ (pushforwardId X).inv.app T.X₂
    τ₃ := a.τ₃ ≫ (pushforwardId X).inv.app T.X₃
    comm₁₂ := by
      change (_ ≫ _) ≫ (pushforward (𝟙 X)).map T.f = S.f ≫ a.τ₂ ≫ _
      rw [Category.assoc,← (pushforwardId X).inv.naturality,Functor.id_map,
        ← Category.assoc,a.comm₁₂,Category.assoc]
    comm₂₃ := by
      change (_ ≫ _) ≫ (pushforward (𝟙 X)).map T.g = S.g ≫ a.τ₃ ≫ _
      rw [Category.assoc,← (pushforwardId X).inv.naturality,Functor.id_map,
        ← Category.assoc,a.comm₂₃,Category.assoc] }
  exact connecting_natural (Category.id_comp p) e d w x

theorem injective_left (e : S.ShortExact) (d : T.ShortExact) (a : S ⟶ T)
    (mono : Function.Injective (coefficient p a.τ₂))
    (mid : Function.Surjective (onSections p a.τ₂ ⊤))
    (last : Function.Injective (onSections p a.τ₃ ⊤)) :
    Function.Injective (coefficient p a.τ₁) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro w hw
  have h : coefficient p S.f w = 0 := by
    apply mono
    rw [← coefficient_comp,← a.comm₁₂,coefficient_comp,hw,map_zero,map_zero]
  obtain ⟨u,rfl⟩ := (coefficient_zero e w).mp h
  rw [boundary_square p e d a] at hw
  obtain ⟨y,hy⟩ := (connecting_zero d _).mp hw
  obtain ⟨x,rfl⟩ := mid y
  apply (connecting_zero e _).mpr
  refine ⟨x,last ?_⟩
  change onSections p (S.g ≫ a.τ₃) ⊤ x = _
  rw [← a.comm₂₃]
  exact hy

end
end ACSP.Inversion.ProjectivePair.Cech.FirstPull
