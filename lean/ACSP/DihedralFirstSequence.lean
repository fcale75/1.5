import ACSP.DihedralFirstExact

/-! # Linear exact sequence for a sheaf quotient with flasque direct image -/
namespace ACSP.Inversion.ProjectivePair.Cech.FirstPull
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Scheme.Modules
noncomputable section
set_option maxHeartbeats 2000000
attribute [local instance] extFirst
variable {k : Type} [Field k] {X Y : Scheme.{0}}
    {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of k)}
    {L M : X.Modules} {f : Y ⟶ X}
    {S : ShortComplex X.Modules} {T : ShortComplex Y.Modules}

def coefficient (p : X ⟶ Spec (CommRingCat.of k)) (a : L ⟶ M) : space p L →ₗ[k] space p M :=
  induced (Category.id_comp p) (a ≫ (pushforwardId X).inv.app M)

theorem coefficient_apply (a : L ⟶ M) (x : space p L) :
    identify p M (coefficient p a x) = (show first ((additiveSheaf X).obj L) from
      identify p L x).comp (Ext.mk₀ ((additiveSheaf X).map a)) (add_zero 1) := by
  unfold coefficient
  rw [induced_apply]
  exact pull_vertical ((additiveSheaf X).map a) _

def connecting (p : X ⟶ Spec (CommRingCat.of k)) (e : S.ShortExact) :
    Sections p S.X₃ ⊤ →ₗ[k] space p S.X₁ :=
  (identify p S.X₁).symm.toLinearMap.comp (sectionBoundary p e)

theorem connecting_apply (e : S.ShortExact) (x : Sections p S.X₃ ⊤) :
    identify p S.X₁ (connecting p e x) = boundary (additive_exact e) x :=
  (identify p _).apply_symm_apply _

theorem connecting_zero (e : S.ShortExact) (x : Sections p S.X₃ ⊤) :
    connecting p e x = 0 ↔ ∃ y : Sections p S.X₂ ⊤, onSections p S.g ⊤ y = x := by
  rw [← (identify p _).injective.eq_iff,connecting_apply,map_zero]
  exact (wholeObject X).connect_eq_zero (additive_exact e) x

theorem coefficient_zero (e : S.ShortExact) (x : space p S.X₁) :
    coefficient p S.f x = 0 ↔ ∃ y, connecting p e y = x := by
  rw [← (identify p S.X₂).injective.eq_iff,coefficient_apply,map_zero]
  exact (exact_boundary (additive_exact e) (identify p S.X₁ x)).trans <|
    exists_congr fun y => ((identify p S.X₁).symm_apply_eq).symm

theorem coefficient_onto (p : X ⟶ Spec (CommRingCat.of k)) (e : S.ShortExact)
    [TopCat.Presheaf.IsFlasque S.X₃.presheaf] : Function.Surjective (coefficient p S.f) := by
  have : TopCat.Sheaf.IsFlasque ((S.map (additiveSheaf X)).X₃) :=
    ‹TopCat.Presheaf.IsFlasque S.X₃.presheaf›
  intro x
  obtain ⟨y,hy⟩ := exact_after (additive_exact e) (identify p S.X₂ x)
  refine ⟨(identify p _).symm y,(identify p _).injective ?_⟩
  rw [coefficient_apply]
  exact (congrArg (fun t : first ((additiveSheaf X).obj S.X₁) =>
    t.comp (Ext.mk₀ ((additiveSheaf X).map S.f)) (add_zero 1))
    ((identify p S.X₁).apply_symm_apply y)).trans hy

end
end ACSP.Inversion.ProjectivePair.Cech.FirstPull
