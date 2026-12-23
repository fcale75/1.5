import ACSP.ProductLineCopies
import ACSP.LinePullbackAcyclic
import ACSP.DihedralSectionZeroLocus

/-! # Global sections after extending scalars to a finite algebra -/
namespace ACSP.OriginDivisor
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Inversion.ProjectivePair Inversion.ProjectivePair.Cech LocalFrameMap
open TwoLines.FiniteKernel
noncomputable section
open scoped Classical
set_option maxHeartbeats 2800000
variable {k B : Type} [Field k] [CommRing B] [Algebra k B]

attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts

theorem all_sections (D : FirstSpace k) (line : locallyFreeOne D.L)
    [FiniteDimensional k B] (a : B →ₐ[k] k) (s : Γ(D.scalarLine B,⊤)) :
    let f := pullback.fst D.p (base k B).hom
    let l := Iso.refl (D.scalarLine B)
    ∃ (v : Fin (Module.finrank k B) → Γ(D.L,⊤))
      (b : Fin (Module.finrank k B) → Γ(pullback D.p (base k B).hom,⊤)),
      s = ∑ i, b i • (show Γ(D.scalarLine B,⊤) from
        (alongSection (i := f) l).app ⊤ (v i)) := by
  intro f l
  let van := D.scalarAcyclic line B
  let Q := D.fromScalars a van
  let π := D.fromBase a van
  let basis := Module.finBasis k B
  have sq : IsPullback π.f Q.projection.left D.p (base k B).hom := by
    unfold Q
    rw [D.second_projection]
    exact IsPullback.of_hasPullback _ _
  have := Q.expansion_iso π basis sq line l rfl
  obtain ⟨t,ht⟩ := (ConcreteCategory.bijective_of_isIso ((Q.expansion π basis).app ⊤)).2 s
  obtain ⟨v,hv⟩ := (section_sum_bijective D.p D.L (Fin (Module.finrank k B)) ⊤).2 t
  refine ⟨v,fun i => Q.localMap ⊤ (basis i),?_⟩
  dsimp only at hv
  rw [← hv,map_sum] at ht
  refine ht.symm.trans (Finset.sum_congr rfl ?_)
  intro i _
  change (copyIn D.L i ≫ Q.expansion π basis).app ⊤ (v i) = _
  rw [Q.expansion_component]
  rfl

end
end ACSP.OriginDivisor
