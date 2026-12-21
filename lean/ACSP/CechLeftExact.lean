import ACSP.CechFlasqueExact
import ACSP.CechSheafMap

/-! # Left exactness of the cochain groups on sheaves of modules -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
noncomputable section
variable {X : Scheme.{0}} {o : X} {s : X ⟶ X}
    {k : Type} [Field k] (p : X ⟶ Spec (CommRingCat.of k))
    (D : Atlas X s o) (S : ShortComplex X.Modules)

theorem terms_inj [Mono S.f] (n : ℕ) : Function.Injective (onTerms p D S.f n) := by
  intro c d h
  funext J
  have mono := (NatTrans.mono_iff_mono_app ((Scheme.Modules.toPresheaf X).map S.f)).mp
    ((Scheme.Modules.toPresheaf X).map_mono S.f) (.op (region D J.val))
  exact (AddCommGrpCat.mono_iff_injective _).mp mono (congrFun h J)

theorem terms_kernel [Mono S.f] (ex : S.Exact) {n : ℕ} (c : group p S.X₂ D n)
    (hc : onTerms p D S.g n c = 0) : ∃ b, onTerms p D S.f n b = c := by
  have h := ex.map_of_mono_of_preservesKernel (Scheme.Modules.toPresheaf X)
    inferInstance inferInstance
  have lift (J : indices D n) : ∃ t, onSections p S.f (region D J.val) t = c J :=
    TopCat.Presheaf.sections_exact_of_exact (U := region D J.val) h (s := c J) (congrFun hc J)
  choose b hb using lift
  exact ⟨b,funext hb⟩

theorem terms_zero (n : ℕ) (c : group p S.X₁ D n) :
    onTerms p D S.g n (onTerms p D S.f n c) = 0 := by
  change onTerms p D (S.f ≫ S.g) n c = 0
  rw [S.zero]
  rfl

theorem terms_onto (n : ℕ) (onto : ∀ J : indices D n, Function.Surjective (S.g.app (region D J.val))) :
    Function.Surjective (onTerms p D S.g n) := by
  intro c
  choose b hb using fun J => onto J (c J)
  exact ⟨b,funext hb⟩

variable [CharP k 2] [TopCat.Presheaf.IsFlasque S.X₂.presheaf]

theorem terms_primitive {n : ℕ} {c : group p S.X₁ D (n+1)} (hc : d p S.X₁ D (n+1) c = 0) :
    ∃ b, d p S.X₂ D n b = onTerms p D S.f (n+1) c ∧
      d p S.X₃ D n (onTerms p D S.g n b) = 0 := by
  obtain ⟨b,hb⟩ := flasque_exact p S.X₂ D n (onTerms p D S.f (n+1) c)
    (by rw [map_d,hc,map_zero])
  exact ⟨b,hb,by rw [map_d,hb,terms_zero]⟩

end
end ACSP.Inversion.ProjectivePair.Cech
