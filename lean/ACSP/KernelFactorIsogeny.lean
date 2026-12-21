import ACSP.OddKernelMultiples
import ACSP.OddKernelFrames
import ACSP.TranslationQuotient

/-! # Restricting an isogeny to the kernel of a split projection -/
namespace ACSP.Inversion.ProjectivePair.Cech.OddCohomology.Projection
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj LocalFrameMap
noncomputable section
variable {k : Type} [Field k] [IsAlgClosed k]
    {X Y T : Over (Spec (CommRingCat.of k))} [GrpObj X] [GrpObj Y] [GrpObj T]
    [IsProper X.hom] [IsProper T.hom] [IsReduced X.left]
    (p : X ⟶ Y) [IsMonHom p] (i : Y ⟶ X) [IsMonHom i] (split : i ≫ p = 𝟙 Y)
    (a : T ⟶ X) [IsMonHom a]
local notation "K₀" => equalizer p (1 : X ⟶ Y)
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))

omit [IsProper X.hom] [IsProper T.hom] [IsAlgClosed k] [IsReduced X.left]
    [IsMonHom a] [GrpObj T] in
theorem factor_inclusion (ha : a ≫ p = 1) :
    (a ≫ first p i split) ≫ inclusion p = a := by
  rw [Category.assoc,first_inclusion,GrpObj.comp_div,Category.comp_id,← Category.assoc,
    ha,one_comp,div_one]

include split in
theorem isogeny_to_kernel (ha : a ≫ p = 1)
    (onto : ∀ x : pt ⟶ K₀, ∃ t : pt ⟶ T, t ≫ a = x ≫ inclusion p)
    (b : X ⟶ T) {n : ℕ} (composite : a ≫ b = (𝟙 T)^n)
    (source : Etale ((𝟙 T)^n).left) (target : Etale (multiplyKernel p n).left) :
    let f := a ≫ first p i split
    IsFinite f.left ∧ Etale f.left ∧ Surjective f.left := by
  intro f
  have := kernel_proper p i split
  have := kernel_reduced p i split
  let g := inclusion p ≫ b
  have fac : f ≫ inclusion p = a := factor_inclusion p i split a ha
  have one : f ≫ g = (𝟙 T)^n := by rw [← Category.assoc,fac,composite]
  have sur : ∀ x : pt ⟶ K₀, ∃ t : pt ⟶ T, t ≫ f = x := by
    intro x
    obtain ⟨t,ht⟩ := onto x
    refine ⟨t,(cancel_mono (inclusion p)).mp ?_⟩
    rw [Category.assoc,fac,ht]
  have two : g ≫ f = multiplyKernel p n := by
    apply proper_ext
    intro x
    obtain ⟨t,rfl⟩ := sur x
    apply (cancel_mono (inclusion p)).mp
    simp only [Category.assoc,multiply_inc,← Category.assoc f g,one,fac]
    rw [← Category.assoc f (inclusion p),fac,pow_comp,Category.id_comp,comp_pow,comp_pow (𝟙 X),Category.comp_id,comp_pow]
  obtain ⟨fin,et⟩ := finite_etale_of_composites f g (by rwa [one]) (by rwa [two])
  exact ⟨fin,et,proper_surjective f sur⟩

end
end ACSP.Inversion.ProjectivePair.Cech.OddCohomology.Projection
