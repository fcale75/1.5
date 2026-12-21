import ACSP.ProperRigidityOpen
import ACSP.ReducedFiberProduct

/-! # Rigidity for maps to a separated scheme locally of finite type

The Picard scheme may have infinitely many components. The target
therefore need not be proper. -/
namespace ACSP.Inversion.ProjectivePair.Cech.Rigidity
open AlgebraicGeometry CategoryTheory MonObj MonoidalCategory CartesianMonoidalCategory LocalFrameMap
noncomputable section
variable {k : Type} [Field k] [IsAlgClosed k]
    {X Y Z : Over (Spec (CommRingCat.of k))}
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
local notation "s" => IsLocalRing.closedPoint k
set_option maxHeartbeats 1900000

variable [IsSeparated Z.hom] [LocallyOfFiniteType Z.hom]

theorem ext_on_points [IsProper X.hom] [AlgebraicGeometry.IsReduced X.left]
    {f g : X ⟶ Z} {V : Set X.left} (op : IsOpen V) (dense : Dense V)
    (h : ∀ x : pt ⟶ X, x.left s ∈ V → x ≫ f = x ≫ g) : f = g := by
  have : LocallyOfFiniteType (f.left ≫ Z.hom) := by rw [Over.w]; infer_instance
  ext1
  refine ext_of_apply_eq Z.hom V op.isLocallyClosed dense ?_ ((Over.w f).trans (Over.w g).symm)
  intro z hz cz
  let a : pt ⟶ X := Over.homMk (pointOfClosedPoint X.hom z cz) (pointOfClosedPoint_comp _ _ _)
  have ha : a.left s = z := pointOfClosedPoint_apply _ _ _ _
  rw [← ha]
  exact congrArg (fun u : pt ⟶ Z => u.left s) (h a (ha.symm ▸ hz))

variable [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]

set_option backward.isDefEq.respectTransparency false in
theorem slice_constant (F : X ⊗ X ⟶ Z) (o : pt ⟶ X) (z : pt ⟶ Z)
    (axis : ∀ b : pt ⟶ X, lift o b ≫ F = z)
    (y : pt ⟶ X) :
    lift (𝟙 X) (toBase X ≫ y) ≫ F = lift (𝟙 X) (toBase X ≫ o) ≫ F := by
  have : IsProper (X ⊗ X).hom := by
    change IsProper (Limits.pullback.fst X.hom X.hom ≫ X.hom)
    infer_instance
  let i := Z.left.affineCover.idx (z.left s)
  let j := Z.left.affineCover.f i
  have test (a : pt ⟶ X ⊗ X) (ha : a ≫ fst X X = o) :
      (a ≫ F).left s ∈ Set.range j := by
    have e : a = lift o (a ≫ snd X X) := by
      rw [← ha,← comp_lift,lift_fst_snd,Category.comp_id]
    rw [e,axis]
    exact Z.left.affineCover.covers _
  obtain ⟨V,op,nv,good⟩ := neighbourhood (fst X X) F o (Set.range j)
    (IsOpenImmersion.isOpen_range j) test
  apply ext_on_points op (op.dense ⟨_,nv⟩)
  intro a ha
  let l : X ⟶ X ⊗ X := lift (toBase X ≫ a) (𝟙 X)
  have sub : Set.range (l ≫ F).left ⊆ Set.range j := by
    rintro _ ⟨x,rfl⟩
    apply good (l.left x)
    change (l ≫ fst X X).left x ∈ V
    rw [show l ≫ fst X X = toBase X ≫ a from lift_fst _ _]
    change a.left (X.hom x) ∈ V
    rwa [Subsingleton.elim (X.hom x) s]
  have eq (b : pt ⟶ X) : a ≫ lift (𝟙 X) (toBase X ≫ b) = b ≫ l := by
    have base (c : pt ⟶ X) : c ≫ toBase X = 𝟙 pt := (comp_toBase c).trans (by ext1; rfl)
    unfold l
    rw [comp_lift,comp_lift,← Category.assoc,← Category.assoc,base,base,
      Category.id_comp,Category.id_comp,Category.comp_id,Category.comp_id]
  rw [← Category.assoc,← Category.assoc,eq,eq,Category.assoc,Category.assoc]
  exact constant_in_affine _ _ _ j sub

end
end ACSP.Inversion.ProjectivePair.Cech.Rigidity
