import ACSP.ShiftFiberSquare

namespace ACSP.Inversion.ProjectivePair.Cech.FirstSpace
open AlgebraicGeometry CategoryTheory MonObj ACSP.TwoLines.FiniteKernel
open Scheme.Modules
noncomputable section
set_option maxHeartbeats 3100000
variable {k A B : Type} [Field k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    (C : FirstSpace k) (a : A →ₐ[k] k) (b : B →ₐ[k] k)
    (h : affineAcyclic (C.scalarLine A)) (l : affineAcyclic (C.scalarLine B))
    {T W : Over (Spec (CommRingCat.of k))}
    (z : T ⟶ C.overSpace) (s : T ⟶ base k A)

open TensorProduct Algebra.TensorProduct

theorem pair_parameters (m : T ⟶ base k B) :
    ∃ u : T ⟶ base k (A ⊗[k] B),
      u ≫ change includeLeft = s ∧ u ≫ change includeRight = m := by
  let p := change (includeLeft : A →ₐ[k] A ⊗[k] B)
  let q := change (includeRight : B →ₐ[k] A ⊗[k] B)
  have h : IsPullback p.left q.left (base k A).hom (base k B).hom :=
    isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct k A B)
  have e : s.left ≫ (base k A).hom = m.left ≫ (base k B).hom :=
    (Over.w s).trans (Over.w m).symm
  let u : T ⟶ base k (A ⊗[k] B) := Over.homMk (h.lift _ _ e) (by
    rw [← Over.w p,← Category.assoc,h.lift_fst,Over.w])
  refine ⟨u,?_,?_⟩
  · ext1
    exact h.lift_fst _ _ _
  · ext1
    exact h.lift_snd _ _ _

end
end ACSP.Inversion.ProjectivePair.Cech.FirstSpace
