import ACSP.LineFrameSections

/-! # The linear equivalence between the two descriptions of global sections -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace
open ACSP.Arithmetic.HamiltonSplit
noncomputable section
variable {k P : Type} [Field k] {X : Scheme.{0}} {U V : X.Opens}
    {p : X ⟶ Spec (CommRingCat.of k)} {r : P → (Spec (CommRingCat.of k) ⟶ X)}
    {L : X.Modules}
set_option maxHeartbeats 1200000
open LocalFrameMap RationalValue

namespace PointFrames
variable (B : PointFrames p r L)
variable [AddCommGroup P] {R : LocalFunctions k P} {F : LocalFunctions.Frame k P}

def toFunctions (g : Germs r R) (c : B.Compatible F) : Sections p L ⊤ →ₗ[k] R.sections F where
  toFun z := ⟨_,B.section_mem g c z⟩
  map_add' a b := Subtype.ext (funext fun x => map_add (B.ev x (U := ⊤) trivial) a b)
  map_smul' a b := Subtype.ext (funext fun x => map_smul (B.ev x (U := ⊤) trivial) a b)

variable [AlgebraicGeometry.IsReduced X] [JacobsonSpace X]

def equivalence (g : Germs r R) (c : B.Compatible F) :
    Sections p L ⊤ ≃ₗ[k] R.sections F := by
  apply LinearEquiv.ofBijective (B.toFunctions g c)
  constructor
  · intro s t h
    exact B.eq_of_ev s t fun x _ => congrFun (congrArg Subtype.val h) x
  · intro f
    obtain ⟨z,hz⟩ := B.glue f.val (B.represented g c f)
    exact ⟨z,Subtype.ext (funext hz)⟩

theorem realize_value (g : Germs r R) (c : B.Compatible F) (x : P) (f : R.sections F) :
    B.ev x (U := ⊤) trivial ((B.equivalence g c).symm f) = f.val x :=
  congrFun (congrArg Subtype.val ((B.equivalence g c).apply_symm_apply f)) x

theorem realize_generates (g : Germs r R) (c : B.Compatible F) (x : P) (f : R.sections F) :
    GeneratesNear L (origin (r x)) ((B.equivalence g c).symm f) ↔ f.val x ≠ 0 := by
  rw [← B.ev_ne x (U := ⊤) trivial,B.realize_value]

end PointFrames
end
end ACSP.Inversion.ProjectivePair.Cech
