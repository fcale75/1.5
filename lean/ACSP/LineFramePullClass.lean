import ACSP.LineFramePullValue

/-! # Geometric pullback gives the prescribed change of coordinates -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace
open ACSP.Arithmetic.HamiltonSplit
noncomputable section
variable {k P : Type} [Field k] {X : Scheme.{0}} {U V : X.Opens}
    {p : X ⟶ Spec (CommRingCat.of k)} {r : P → (Spec (CommRingCat.of k) ⟶ X)}
    {M N L : X.Modules}
set_option maxHeartbeats 1200000
open LocalFrameMap RationalValue

namespace PointFrames
variable (B : PointFrames p r L)
variable (f : X ⟶ X) (σ : P → P) (h : ∀ x, r x ≫ f = r (σ x))

variable [AddCommGroup P] {R : LocalFunctions k P}

include h in
theorem pull_class (g : Germs r R) (A : PointFrames p r M)
    (e : (Scheme.Modules.pullback f).obj L ≅ M) :
    R.Same (LocalFunctions.pullFrame B.coordinates σ) A.coordinates := by
  let D := B.pulled f σ h
  refine LocalFunctions.Same.chain ?_ (A.same_iso D e g)
  apply D.same_of_local g _ 1
  intro x
  obtain ⟨W,hx,t,_,ht⟩ := B.pull_compatible f σ h x
  exact ⟨W,hx,t,ht⟩

theorem nonzero_section [AlgebraicGeometry.IsReduced X] [JacobsonSpace X]
    (g : Germs r R) (s : Γ(L,⊤)) (hs : s ≠ 0) :
    ∃ x, (B.toFunctions g B.compatible_coordinates s).val x ≠ 0 := by
  by_contra! h
  apply hs
  apply B.eq_of_ev
  intro x hx
  rw [map_zero]
  exact h x

end PointFrames
end
end ACSP.Inversion.ProjectivePair.Cech
