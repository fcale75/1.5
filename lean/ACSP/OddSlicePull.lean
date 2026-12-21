import ACSP.OddSliceIdealAction

/-! # The restriction map of evaluation sequences for compatible actions -/
namespace ACSP.Inversion.ProjectivePair.Cech.OddCohomology
open AlgebraicGeometry CategoryTheory MonObj LocalFrameMap
noncomputable section
variable {k P G : Type} [Field k] [AddCommGroup P] [AddCommGroup G]
    {X Y : Over (Spec (CommRingCat.of k))} [GrpObj X] [GrpObj Y]
    (u : Multiplicative G ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X))
    (inc₁ : P →+ G) (i : Y ⟶ X)
    {L : X.left.Modules} {N : Y.left.Modules}

set_option maxHeartbeats 2500000
set_option Elab.async false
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

variable [IsProper Y.hom] [AlgebraicGeometry.IsIntegral Y.left]
    {a : X.left ⟶ X.left} {b : Y.left ⟶ Y.left}
    (ha : a ≫ X.hom = X.hom) (hb : b ≫ Y.hom = Y.hom)
    (sq : i.left ≫ a = b ≫ i.left)
    (m : (A.tower van).Total →ₗ[k] (A.tower van).Total) (n : (B.tower S.levels).Total →ₗ[k] (B.tower S.levels).Total)

structure AtLevel (j : OddIndex) where
  l : OddIndex
  α : bundle L j ⟶ (Scheme.Modules.pushforward a).obj (bundle L l)
  ra : (A.point j).Rigid (A.point l) α
  β : (Scheme.Modules.pullback b).obj (bundle N j) ≅ bundle N l
  rb : (B.point j).Rigid (B.point l) (alongSection β)
  source : ∀ x : A.M j, m ((U).insert j x) = (U).insert l (A.pullIdeal ha ra x)
  target : ∀ y : B.M j, n ((V).insert j y) = (V).insert l (B.pullIdeal hb rb y)

def ActsOnLevels : Prop := ∀ j, Nonempty (S.AtLevel D E van A B ha hb m n j)

variable (acts : S.ActsOnLevels D E van A B ha hb m n)

include sq acts in
theorem ideal_comm (x : (A.tower van).Total) :
    S.idealLimit D E van A B R (m x) = n (S.idealLimit D E van A B R x) := by
  obtain ⟨j,y,rfl⟩ := Module.DirectLimit.exists_of x
  obtain ⟨⟨l,α,ra,β,rb,hm,hn⟩⟩ := acts j
  change S.idealLimit D E van A B R (m ((U).insert j y)) =
    n (S.idealLimit D E van A B R ((U).insert j y))
  erw [hm y]
  refine (S.ideal_insert D E van A B R l (A.pullIdeal ha ra y)).trans ?_
  refine Eq.trans ?_ (congrArg n (S.ideal_insert D E van A B R j y).symm)
  refine Eq.trans ?_ (hn (S.idealAt D E A B R j y)).symm
  exact congrArg ((V).insert l) (S.ideal_action D E A B R ha hb sq ra β rb y)

def restrictionPull (sq : i.left ≫ a = b ≫ i.left)
    (acts : S.ActsOnLevels D E van A B ha hb m n) :
    ACSP.Inversion.Pull (U).evaluation (V).evaluation m n where
  middle := S.idealLimit D E van A B R
  classes := S.atOrigin D E van
  base := S.ideal_constant D E van A B R
  comm := S.ideal_comm D E van A B R ha hb sq m n acts
  over := S.ideal_forget D E van A B R

end SliceBundle
end
end ACSP.Inversion.ProjectivePair.Cech.OddCohomology
