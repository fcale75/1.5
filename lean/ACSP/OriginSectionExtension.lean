import ACSP.GlobalFiniteExtension
import ACSP.UniqueOriginSection
import ACSP.AffinePairAtlas

/-! # All sections vanish on the origin after any finite scalar extension -/
namespace ACSP.OriginDivisor
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Inversion.ProjectivePair Inversion.ProjectivePair.Cech LocalFrameMap
open TwoLines.FiniteKernel
noncomputable section
open scoped Classical
set_option maxHeartbeats 2800000
variable {k B : Type} [Field k] [CommRing B] [Algebra k B]

open SectionDivisor

theorem vanishing {X Y : Scheme.{0}} {L : X.Modules}
    {o : Spec (CommRingCat.of k) ⟶ X} (h : onlySection L o)
    (f : Y ⟶ X) (fac : ∃ b, b ≫ o = f) (v : Γ(L,⊤)) : (pull f L).app ⊤ v = 0 := by
  obtain ⟨s,cut,span⟩ := h
  obtain ⟨a,rfl⟩ := span v
  rw [(pull f L).app_smul,(cut _ _).mpr fac,smul_zero]

theorem extension_zero (D : FirstSpace k) (line : locallyFreeOne D.L)
    [FiniteDimensional k B] (a : B →ₐ[k] k)
    {o : Spec (CommRingCat.of k) ⟶ D.X} (h : onlySection D.L o)
    {Y : Scheme.{0}} (t : Y ⟶ pullback D.p (base k B).hom)
    (fac : ∃ b, b ≫ o = t ≫ pullback.fst D.p (base k B).hom)
    (s : Γ(D.scalarLine B,⊤)) : (pull t (D.scalarLine B)).app ⊤ s = 0 := by
  obtain ⟨v,b,rfl⟩ := all_sections D line a s
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [(pull t (D.scalarLine B)).app_smul]
  have hz := (composite_zero (f := pullback.fst D.p (base k B).hom)
    (Iso.refl (D.scalarLine B)) (v i) t).mpr (vanishing h _ fac _)
  rw [hz,smul_zero]

variable {C : Over (Spec (CommRingCat.of k))} [GrpObj C] [IsProper C.hom]
    [AlgebraicGeometry.IsIntegral C.left] [IsAlgClosed k]
    {L : C.left.Modules}

theorem vanishes_over_origin (line : locallyFreeOne L)
    [FiniteDimensional k B] (a : B →ₐ[k] k) (h : onlySection L (identityPoint C))
    {Y : Scheme.{0}} (t : Y ⟶ pullback C.hom (base k B).hom)
    (fac : ∃ b, b ≫ identityPoint C = t ≫ pullback.fst C.hom (base k B).hom)
    (s : Γ((Scheme.Modules.pullback (pullback.fst C.hom (base k B).hom)).obj L,⊤)) :
    (pull t _).app ⊤ s = 0 := by
  have := QuasiCompact.compactSpace_of_compactSpace C.hom
  have aff := AffinePairs.groupScheme C
  have := aff.separated
  have cl := closed_origin (identityPoint C) (identityPoint_over C)
  obtain ⟨U,_⟩ := aff.atlas (𝟙 C.left) (Category.id_comp _) cl rfl
    (show origin (identityPoint C) ∈ (⊤ : C.left.Opens) from trivial)
  let D : FirstSpace k := ⟨C.left,C.hom,L,𝟙 _,_,U,line.acyclic⟩
  exact extension_zero D line a h t fac s

end
end ACSP.OriginDivisor
