import ACSP.CechPointSequence

/-! # The evaluation extension on first cohomology -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory
noncomputable section
variable {X : Scheme.{0}} {o : X} {s : X ⟶ X} {k : Type} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {D : Atlas X s o} {S : ShortComplex X.Modules}

set_option maxHeartbeats 800000

namespace PointSequence
variable (A : PointSequence p D S)

variable [CharP k 2]

theorem connect_injective : Function.Injective A.connect := by
  apply (injective_iff_map_eq_zero _).mpr
  intro c hc
  have r := A.related c
  rw [hc] at r
  exact A.sectionClass_injective (r.zero_right.trans (map_zero _).symm)

theorem forget_connect (c : k) : firstMap p D S.f (A.connect c) = 0 := by
  obtain ⟨z,b,v,hz,_,e,_⟩ := A.related c
  rw [← hz]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  exact ⟨b,Subtype.ext e⟩

include A in
theorem forget_surjective : Function.Surjective (firstMap p D S.f) := by
  have : Mono S.f := A.ex.mono_f
  intro x
  obtain ⟨z,rfl⟩ := (delta p D S.X₂).range.mkQ_surjective x
  obtain ⟨w,hw⟩ := terms_kernel p D S A.ex.exact z.val (A.no_intersections.elim _ _)
  have closed : d p S.X₁ D 1 w = 0 := by
    apply terms_inj p D S 2
    rw [← map_d,hw,LinearMap.mem_ker.mp z.property,map_zero]
  let y : cycles p D S.X₁ := ⟨w,LinearMap.mem_ker.mpr closed⟩
  exact ⟨(delta p D S.X₁).range.mkQ y,congrArg (delta p D S.X₂).range.mkQ
    (show onCycles p D S.f y = z from Subtype.ext hw)⟩

theorem forget_kernel : (firstMap p D S.f).ker = A.connect.range := by
  ext x
  rw [LinearMap.mem_ker]
  constructor
  · obtain ⟨z,rfl⟩ := (delta p D S.X₁).range.mkQ_surjective x
    intro hz
    obtain ⟨b,hb⟩ := (Submodule.Quotient.mk_eq_zero (delta p D S.X₂).range).mp hz
    have clo : d p S.X₃ D 0 (onTerms p D S.g 0 b) = 0 := A.no_intersections.elim _ _
    obtain ⟨v,hv⟩ := glue p S.X₃ D _ clo
    obtain ⟨c,rfl⟩ := A.trivialize.surjective v
    exact ⟨c,A.unique_lift (A.related c) ⟨z,b,A.trivialize c,rfl,rfl,
      congrArg Subtype.val hb,funext hv⟩⟩
  rintro ⟨c,rfl⟩
  exact A.forget_connect c

def extension : Evaluation k (firstCohomology p D S.X₁) (firstCohomology p D S.X₂) where
  «ι» := A.connect
  «π» := firstMap p D S.f
  inj := A.connect_injective
  surj := A.forget_surjective
  exact := A.forget_kernel

end PointSequence

end
end ACSP.Inversion.ProjectivePair.Cech

