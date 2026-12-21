import ACSP.HomOfPoints
import ACSP.OddPointDetection
import ACSP.FiniteKernelPoints

/-! # Endomorphisms on points over arbitrary test rings

All ring identities are tested once on closed points of the original
reduced variety, before any change of base. -/
namespace ACSP.Inversion.ProjectivePair.Cech.OddCohomology
open AlgebraicGeometry CategoryTheory MonObj LocalFrameMap
open ACSP.TwoLines.FiniteKernel
noncomputable section
variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k]
    {X : Over (Spec (CommRingCat.of k))} [GrpObj X]
    [IsProper X.hom] [AlgebraicGeometry.IsReduced X.left]
    {O G : Type} [Ring O] [AddCommGroup G]
    (u : Multiplicative G ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X))
    (ev : O →+* AddMonoid.End G) (f : O → (X ⟶ X))
    (real : ∀ r, realizes u ev r (f r))

include real
omit [CharP k 2] in
theorem realizes_ring :
    f 0 = 1 ∧ f 1 = 𝟙 X ∧ (∀ r s, f (r+s) = f r * f s) ∧
      (∀ r s, f (r*s) = f s ≫ f r) := by
  refine ⟨?_,?_,?_,?_⟩
  · apply proper_ext
    intro x
    obtain ⟨t,rfl⟩ := u.surjective x
    change u (.ofAdd t.toAdd) ≫ f 0 = _
    rw [real 0 t.toAdd,map_zero,comp_one]
    exact map_one u
  · apply proper_ext
    intro x
    obtain ⟨t,rfl⟩ := u.surjective x
    change u (.ofAdd t.toAdd) ≫ f 1 = _
    rw [real 1 t.toAdd,map_one,Category.comp_id]
    rfl
  · intro r s
    apply proper_ext
    intro x
    obtain ⟨t,rfl⟩ := u.surjective x
    change u (.ofAdd t.toAdd) ≫ f (r+s) = u (.ofAdd t.toAdd) ≫ _
    rw [comp_mul,real r t.toAdd,real s t.toAdd,real (r+s) t.toAdd,
      map_add]
    exact map_mul u (.ofAdd (ev r t.toAdd)) (.ofAdd (ev s t.toAdd))
  · intro r s
    ext1
    exact (detects_product u ev s r (f s) (f r) (f (r*s)) (real s) (real r) (real _)).symm

variable [IsCommMonObj X] (A : Type) [CommRing A] [Algebra k A]
def testAction : O →+* AddMonoid.End (Additive (base k A ⟶ X)) where
  toFun r := {
    toFun x := .ofMul (x.toMul ≫ f r)
    map_zero' := by
      have := SquareZero.hom_of_labels u u (f r) (ev r) (real r)
      exact congrArg Additive.ofMul (one_comp (f r) (X := base k A))
    map_add' := by
      have := SquareZero.hom_of_labels u u (f r) (ev r) (real r)
      intro x y
      exact congrArg Additive.ofMul (mul_comp x.toMul y.toMul (f r)) }
  map_zero' := by
    apply AddMonoidHom.ext
    intro x
    change Additive.ofMul (x.toMul ≫ f 0) = _
    rw [(realizes_ring u ev f real).1,comp_one]; rfl
  map_one' := by
    apply AddMonoidHom.ext
    intro x
    change Additive.ofMul (x.toMul ≫ f 1) = _
    rw [(realizes_ring u ev f real).2.1,Category.comp_id]; rfl
  map_add' r s := by
    apply AddMonoidHom.ext
    intro x
    change Additive.ofMul (x.toMul ≫ f (r+s)) = _
    rw [(realizes_ring u ev f real).2.2.1,comp_mul]; rfl
  map_mul' r s := by
    apply AddMonoidHom.ext
    intro x
    change Additive.ofMul (x.toMul ≫ f (r*s)) = _
    rw [(realizes_ring u ev f real).2.2.2,← Category.assoc]; rfl

end
end ACSP.Inversion.ProjectivePair.Cech.OddCohomology
