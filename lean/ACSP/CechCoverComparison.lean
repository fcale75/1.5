import ACSP.CechFirstComparison

/-! # Positive Čech classes inject into sheaf cohomology upstairs -/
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
local notation "F" => Scheme.Modules.pushforward f

theorem compare_on_preimages (N : Y.Modules) (localVan : affineAcyclic N) (n : ℕ) :
    Nonempty (positiveCech p ((F).obj N) D n ↪ sheafCohomology N (n+1)) := by
  induction n generalizing N with
  | zero =>
    let S := ShortComplex.mk _ _ (cokernel.condition (Injective.ι N))
    have ex : S.ShortExact := {
      exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel (Injective.ι N)) }
    have := ex.mono_f
    have : TopCat.Presheaf.IsFlasque S.X₂.presheaf :=
      injective_module_flasque (Injective.under N)
    let T := S.map (F)
    have : Mono T.f := (F).map_mono S.f
    have : TopCat.Presheaf.IsFlasque T.X₂.presheaf :=
      TopCat.Presheaf.IsFlasque.pushforward_isFlasque S.X₂.presheaf f.base
    obtain ⟨δ,hδ⟩ := first_connecting ex
    exact first_class_inj p D T
      (ex.exact.map_of_mono_of_preservesKernel (F) inferInstance inferInstance) δ hδ
  | succ n ih =>
    let S := ShortComplex.mk _ _ (cokernel.condition (Injective.ι N))
    have ex : S.ShortExact := {
      exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel (Injective.ι N)) }
    have := ex.mono_f
    have : TopCat.Presheaf.IsFlasque S.X₂.presheaf :=
      injective_module_flasque (Injective.under N)
    let T := S.map (F)
    have : Mono T.f := (F).map_mono S.f
    have : TopCat.Presheaf.IsFlasque T.X₂.presheaf :=
      TopCat.Presheaf.IsFlasque.pushforward_isFlasque S.X₂.presheaf f.base
    have onto (J : indices D n) : Function.Surjective (T.g.app (region D J.val)) := by
      have : Nonempty J.val := Finset.card_pos.mp (by rw [J.property.2]; omega) |>.to_subtype
      have a : IsAffineOpen (region D J.val) := IsAffineOpen.iInf (fun j : J.val => D.affine j.val)
      exact onto_affine ex localVan _ (a.preimage f)
    obtain ⟨e⟩ := shift_class_inj p D T
      (ex.exact.map_of_mono_of_preservesKernel (F) inferInstance inferInstance) n onto
    obtain ⟨a⟩ := ih S.X₃ (quotient_affine ex localVan)
    obtain ⟨b⟩ := higher_connecting ex n
    exact ⟨e.trans (a.trans b)⟩

theorem compare_finite (M : X.Modules) (localVan : affineAcyclic ((Scheme.Modules.pullback f).obj M)) :
    FiniteComparison p M D f :=
  ⟨⟨(pushforwardZero f _).toEmbedding⟩,compare_on_preimages p D f _ localVan⟩

end
end ACSP.Inversion.ProjectivePair.Cech
