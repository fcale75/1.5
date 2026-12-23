import ACSP.DihedralRootSplitting
import ACSP.DegreeOneBound
import ACSP.DihedralAdelicRoot

/-! # Injectivity of restriction to the long root in measurable cohomology -/
namespace ACSP.Sp
open Matrix Kernel Kernel.CircleExtension TopologicalSpace
noncomputable section

theorem longRootRestriction (I K : Type) [Fintype I] [DecidableEq I] [Field K]
    [CharZero K] [TopologicalSpace K] [IsTopologicalRing K] [PolishSpace K] :
    LongRootRestriction I K := by
  intro i f hf
  let : MeasurableSpace (GroupSp I K) := borel _
  let : BorelSpace (GroupSp I K) := ⟨rfl⟩
  let : MeasurableSpace (SpecialLinearGroup (Fin 2) K) := borel _
  let : BorelSpace (SpecialLinearGroup (Fin 2) K) := ⟨rfl⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro z
  obtain ⟨c,rfl⟩ := QuotientAddGroup.mk'_surjective
    (borelBoundaries (1 : Unit →* GroupSp I K)) z
  change (↑(restrictBorel (1 : Unit →* GroupSp I K) f hf.continuous.measurable c) :
    BorelKernel (1 : Unit →* SpecialLinearGroup (Fin 2) K)) = 0 →
      (↑c : BorelKernel (1 : Unit →* GroupSp I K)) = 0
  rw [QuotientAddGroup.eq_zero_iff,QuotientAddGroup.eq_zero_iff,abstract_split_iff]
  rintro ⟨t,_,ht⟩
  let s := MonoidHom.mk' (fun g => (⟨f g,t g⟩ : CircleExtension c)) (by
    intro g h
    refine CircleExtension.ext (map_mul f g h) ?_
    have e : c.val (f g,f h) = t g + t h - t (g*h) := ht g h
    change t (g*h) = t g + t h - c.val (f g,f h)
    rw [e,sub_sub_cancel])
  exact hf.splits_extension c s (fun _ => rfl)

end
end ACSP.Sp

namespace ACSP.Arithmetic
open Kernel
noncomputable section
variable {ι R P : Type} [Group R] [Group P] [TopologicalSpace P]
    {N : LocalGroups ι} {ρ : R →* N.H}

theorem TrivialAway.chart (v : N.Place P) (h : TrivialAway ρ v.v) :
    letI := v.factor.normal
    Subsingleton (MeasurableMeta ((QuotientGroup.mk' v.factor.incl.range).comp ρ)) := by
  let H := (N.factor v.v).incl.range
  have e : v.factor.incl.range = H := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      exact ⟨v.chart x,rfl⟩
    rintro _ ⟨x,rfl⟩
    obtain ⟨y,rfl⟩ := v.chart.surjective x
    exact ⟨y,rfl⟩
  have aux (J : Subgroup N.H) (n : J.Normal) (eq : J = H) :
      Subsingleton (MeasurableMeta ((QuotientGroup.mk' J).comp ρ)) := by
    subst J
    exact h
  exact aux _ v.factor.normal e

end
end ACSP.Arithmetic
