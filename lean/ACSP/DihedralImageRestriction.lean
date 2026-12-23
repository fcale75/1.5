import ACSP.DihedralMoveShears
import ACSP.DihedralShearSplitting
import ACSP.DihedralRootRestriction

/-! # Injectivity of restriction to the image in the split factor -/
namespace ACSP.Sp.RankOne
open Matrix Module
open scoped Matrix
noncomputable section
variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]

open Kernel Kernel.CircleExtension TopologicalSpace
variable {p : ℕ} [Fact p.Prime] {L : Type} [Fintype L] [DecidableEq L]
    {ρ : GroupSp I ℚ_[p] →* GroupSp L ℚ_[p]}
    (hr : PreservesRelations ρ) (ct : Continuous ρ) (i : I) (j : L)

include hr i j in
theorem PreservesRelations.restriction : Function.Injective (planeRestriction ρ ct) := by
  let : MeasurableSpace (GroupSp L ℚ_[p]) := borel _
  let : BorelSpace (GroupSp L ℚ_[p]) := ⟨rfl⟩
  let : MeasurableSpace (GroupSp I ℚ_[p]) := borel _
  let : BorelSpace (GroupSp I ℚ_[p]) := ⟨rfl⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro z
  obtain ⟨c,rfl⟩ := QuotientAddGroup.mk'_surjective
    (borelBoundaries (1 : Unit →* GroupSp L ℚ_[p])) z
  change (↑(restrictBorel (1 : Unit →* GroupSp L ℚ_[p]) ρ ct.measurable c) :
    BorelKernel (1 : Unit →* GroupSp I ℚ_[p])) = 0 →
      (↑c : BorelKernel (1 : Unit →* GroupSp L ℚ_[p])) = 0
  rw [QuotientAddGroup.eq_zero_iff,QuotientAddGroup.eq_zero_iff,abstract_split_iff c]
  rintro ⟨t,_,ht⟩
  let s := MonoidHom.mk' (fun g => (⟨ρ g,t g⟩ : CircleExtension c)) (by
    intro g h
    refine CircleExtension.ext (map_mul ρ g h) ?_
    have e : c.val (ρ g,ρ h) = t g + t h - t (g*h) := ht g h
    change t (g*h) = t g + t h - c.val (ρ g,ρ h)
    rw [e,sub_sub_cancel])
  obtain ⟨g,hx,hy⟩ := hr.coordinate ct i j
  let f := (MulAut.conj g).toMonoidHom.comp ρ
  have hf : Function.Injective f := (MulAut.conj g).injective.comp hr.inj
  let u : CircleExtension c := ⟨g,0⟩
  apply split_of_shears hf hx hy c ((MulAut.conj u).toMonoidHom.comp s)
  intro z
  change proj (u * s z * u⁻¹) = g * ρ z * g⁻¹
  rw [map_mul,map_mul,map_inv]
  rfl

end
end ACSP.Sp.RankOne
