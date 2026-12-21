import ACSP.OddSliceIdeal

/-! # Restriction of the evaluation extension in the direct limit -/
namespace ACSP.Inversion.ProjectivePair.Cech.OddCohomology
open AlgebraicGeometry CategoryTheory MonObj LocalFrameMap
noncomputable section
variable {k P G : Type} [Field k] [AddCommGroup P] [AddCommGroup G]
    {X Y : Over (Spec (CommRingCat.of k))} [GrpObj X] [GrpObj Y]
    (u : Multiplicative G ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X))
    (inc₁ : P →+ G) (i : Y ⟶ X)
    {L : X.left.Modules} {N : Y.left.Modules}

set_option maxHeartbeats 1800000
namespace SliceBundle
variable {u inc₁ i} (S : SliceBundle u inc₁ i L N)
    {o : X.left} {s : X.left ⟶ X.left} (D : Atlas X.left s o)
    {w : Y.left} {v : Y.left ⟶ Y.left} (E : Atlas Y.left v w)
    (van : ∀ j, affineAcyclic (bundle L j))
    [CharP k 2] [IsCommMonObj X] [IsMonHom i]


variable (A : OriginData D L) (B : OriginData E N)

variable (R : S.RigidAtZero D E A B)

open scoped Classical
local notation "U" => A.tower van
local notation "V" => B.tower S.levels

def idealLimit : (U).Total →ₗ[k] (V).Total :=
  Module.DirectLimit.lift k OddIndex (U).middle (U).changeLevel
    (fun j => ((V).insert j).comp (S.idealAt D E A B R j)) (by
      intro j l h x
      change (V).insert l (S.idealAt D E A B R l (A.move j l h x)) = (V).insert j (S.idealAt D E A B R j x)
      erw [S.ideal_step D E A B R h x]
      exact (V).insert_change h _)

include R in
theorem ideal_insert (j : OddIndex) (x : A.M j) :
    S.idealLimit D E van A B R ((U).insert j x) = (V).insert j (S.idealAt D E A B R j x) := by
  unfold idealLimit PointedTower.insert
  erw [Module.DirectLimit.lift_of]
  rfl

include R in
theorem ideal_constant (a : k) :
    S.idealLimit D E van A B R ((U).point a) = (V).point a := by
  erw [← (U).insert_point 1,← (V).insert_point 1,S.ideal_insert]
  exact congrArg ((V).insert 1) ((R 1).connect (Over.w (sliceAt u inc₁ i 0)) (B.acyclic 1) a)

include R in
theorem ideal_forget (x : (U).Total) :
    (V).project (S.idealLimit D E van A B R x) =
      S.atOrigin D E van ((U).project x) := by
  obtain ⟨j,y,rfl⟩ := Module.DirectLimit.exists_of x
  change (V).project (S.idealLimit D E van A B R ((U).insert j y)) =
    S.atOrigin D E van ((U).project ((U).insert j y))
  refine (congrArg (V).project (S.ideal_insert D E van A B R j y)).trans ?_
  refine ((V).project_insert j (S.idealAt D E A B R j y)).trans ?_
  refine Eq.trans ?_ (congrArg (S.atOrigin D E van) ((U).project_insert j y).symm)
  refine Eq.trans ?_ (S.atOrigin_inc D E van j (((U).ev j).π y)).symm
  exact congrArg (inc E N S.levels j) ((R j).forget (Over.w (sliceAt u inc₁ i 0))
    (B.acyclic j) (S.levels j) y)

end SliceBundle
end
end ACSP.Inversion.ProjectivePair.Cech.OddCohomology
