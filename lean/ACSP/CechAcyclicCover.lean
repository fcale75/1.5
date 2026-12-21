import ACSP.CechAcyclicShift

/-! # Vanishing on the source implies exactness on the finite cover -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
noncomputable section
variable {X : Scheme.{0}} {o : X} {s : X ⟶ X}
    {k : Type} [Field k] (p : X ⟶ Spec (CommRingCat.of k))
    (D : Atlas X s o)

open CategoryTheory.Limits
variable [CharP k 2] [IsAffineHom (pullback.diagonal (terminal.from X))]
    {Y : Scheme.{0}} (f : Y ⟶ X) [IsAffineHom f]

theorem exact_of_affine_acyclic (N : Y.Modules) (n : ℕ) (localVan : affineAcyclic N)
    (van : Subsingleton (sheafCohomology N (n+1))) :
    exactAt p ((Scheme.Modules.pushforward f).obj N) D n := by
  induction n generalizing N with
  | zero =>
    let S := ShortComplex.mk _ _ (cokernel.condition (Injective.ι N))
    have ex : S.ShortExact := {
      exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel (Injective.ι N)) }
    have := ex.mono_f
    have : TopCat.Presheaf.IsFlasque S.X₂.presheaf :=
      injective_module_flasque (Injective.under N)
    exact shift_global p D f S ex.exact (onto_global ex van)
  | succ n ih =>
    let S := ShortComplex.mk _ _ (cokernel.condition (Injective.ι N))
    have ex : S.ShortExact := {
      exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel (Injective.ι N)) }
    have := ex.mono_f
    have : TopCat.Presheaf.IsFlasque S.X₂.presheaf :=
      injective_module_flasque (Injective.under N)
    exact shift_affine p D f S ex.exact (onto_affine ex localVan) n
      (ih S.X₃ (quotient_affine ex localVan) (quotient_global ex n van))

theorem index_of_affine_acyclic (M : X.Modules)
    (localVan : affineAcyclic ((Scheme.Modules.pullback f).obj M))
    (van : ∀ n : ℕ, n ≠ 1 → Subsingleton (sheafCohomology
      ((Scheme.Modules.pullback f).obj M) n)) : indexOne p (directImage M f) D := by
  let e := pushforwardZero f ((Scheme.Modules.pullback f).obj M)
  exact ⟨⟨fun x y => e.injective ((van 0 (by decide)).elim _ _)⟩,
    fun n => exact_of_affine_acyclic p D f _ (n+1) localVan (van _ (by omega))⟩

end
end ACSP.Inversion.ProjectivePair.Cech
