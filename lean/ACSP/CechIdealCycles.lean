import ACSP.CechPointExact
import ACSP.CechEvaluation

/-! # Removing the origin does not change the group of Čech one-cocycles -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory
noncomputable section
variable {X : Scheme.{0}} {o : X} {s : X ⟶ X} {k : Type} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {D : Atlas X s o} {S : ShortComplex X.Modules}

set_option maxHeartbeats 800000

namespace PointSequence
variable (A : PointSequence p D S)

variable [CharP k 2]


include A in
omit [CharP k 2] in
theorem cycles_bijective : Function.Bijective (onCycles p D S.f) := by
  have : Mono S.f := A.ex.mono_f
  constructor
  · intro x y e
    exact Subtype.ext (terms_inj p D S 1 (congrArg Subtype.val e))
  intro z
  obtain ⟨w,hw⟩ := terms_kernel p D S A.ex.exact z.val (A.no_intersections.elim _ _)
  have closed : d p S.X₁ D 1 w = 0 := by
    apply terms_inj p D S 2
    rw [← map_d,hw,LinearMap.mem_ker.mp z.property,map_zero]
  exact ⟨⟨w,LinearMap.mem_ker.mpr closed⟩,Subtype.ext hw⟩

def unforget : cycles p D S.X₂ ≃ₗ[k] cycles p D S.X₁ :=
  (LinearEquiv.ofBijective _ A.cycles_bijective).symm

omit [CharP k 2] in
theorem unforget_val (z : cycles p D S.X₂) :
    onTerms p D S.f 1 (A.unforget z).val = z.val :=
  congrArg Subtype.val (A.unforget.symm_apply_apply z)

theorem unforget_boundary (b : group p S.X₂ D 0) (c : k)
    (ev : globalMap p D S.X₃ (A.trivialize c) = onTerms p D S.g 0 b) :
    (delta p D S.X₁).range.mkQ (A.unforget (delta p D S.X₂ b)) = A.connect c :=
  A.unique_lift ⟨_,b,A.trivialize c,rfl,rfl,(A.unforget_val (delta p D S.X₂ b)).symm,ev⟩ (A.related c)

end PointSequence
end
end ACSP.Inversion.ProjectivePair.Cech

