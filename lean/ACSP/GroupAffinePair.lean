import ACSP.AffinePairRefinement
import ACSP.DeckGroupScheme

/-! # A common affine neighborhood by translation

For rational points x and y the conditions zx ∈ U and zy ∈ U define
two nonempty open sets in an irreducible group. Their intersection
has a rational point z. Pull U back by left translation by z.
-/
namespace ACSP.Inversion.ProjectivePair
open AlgebraicGeometry CategoryTheory MonObj Cech.LocalFrameMap
noncomputable section
variable {k : Type} [Field k] {X : Over (Spec (CommRingCat.of k))} [GrpObj X]
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
local notation "o" => IsLocalRing.closedPoint k

def leftShift (a : pt ⟶ X) : X ⟶ X := (toBase X ≫ a) * 𝟙 X

theorem leftShift_point (x a : pt ⟶ X) : x ≫ leftShift a = a * x := by
  have e : x ≫ toBase X = 𝟙 pt := (comp_toBase x).trans (by ext1; rfl)
  rw [leftShift,comp_mul,Category.comp_id,← Category.assoc,e,Category.id_comp]

theorem leftShift_cancel (a b : pt ⟶ X) (h : b*a = 1) :
    leftShift a ≫ leftShift b = 𝟙 X := by
  unfold leftShift
  rw [comp_mul,← Category.assoc,comp_toBase,Category.comp_id,← _root_.mul_assoc,
    ← comp_mul,h,comp_one,_root_.one_mul]

theorem leftShift_iso (a : pt ⟶ X) : IsIso (leftShift a).left :=
  ⟨(leftShift a⁻¹).left,congrArg Over.Hom.left (leftShift_cancel a a⁻¹ (inv_mul_cancel _)),
    congrArg Over.Hom.left (leftShift_cancel a⁻¹ a (mul_inv_cancel _))⟩

variable [IsAlgClosed k] [LocallyOfFiniteType X.hom]

omit [GrpObj X] in
theorem point_specializing (x : X.left) : ∃ a : pt ⟶ X, x ⤳ a.left o := by
  have : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
  obtain ⟨y,hy,c⟩ := nonempty_inter_closedPoints
    (show (closure ({x} : Set X.left)).Nonempty from ⟨x,subset_closure rfl⟩)
    isClosed_closure.isLocallyClosed
  change IsClosed ({y} : Set X.left) at c
  refine ⟨Over.homMk (pointOfClosedPoint X.hom y c) (pointOfClosedPoint_comp X.hom y c),?_⟩
  change x ⤳ pointOfClosedPoint X.hom y c o
  exact (pointOfClosedPoint_apply X.hom y c (IsLocalRing.closedPoint k)).symm ▸
    (specializes_iff_mem_closure.mpr hy : x ⤳ y)

set_option maxHeartbeats 1200000
theorem group_commonAffine [AlgebraicGeometry.IsIntegral X.left] :
    commonAffine X.left := by
  intro x y
  obtain ⟨a,hx⟩ := point_specializing (X := X) x
  obtain ⟨b,hy⟩ := point_specializing (X := X) y
  let idpt := (1 : pt ⟶ X).left o
  obtain ⟨_,⟨U,aff,rfl⟩,mem,_⟩ := X.left.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ idpt) isOpen_univ
  let V := fun a : pt ⟶ X => (rightTranslate a).left ⁻¹ᵁ U
  have nonempty (a : pt ⟶ X) : (V a : Set X.left).Nonempty := by
    refine ⟨(a⁻¹).left o,?_⟩
    change (a⁻¹ ≫ rightTranslate a).left o ∈ U
    rw [translate_point,inv_mul_cancel]
    exact mem
  have : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
  obtain ⟨z,⟨za,zb⟩,cl⟩ := nonempty_inter_closedPoints
    (nonempty_preirreducible_inter (V a).isOpen (V b).isOpen (nonempty a) (nonempty b))
    ((V a).isOpen.inter (V b).isOpen).isLocallyClosed
  let t : pt ⟶ X := Over.homMk (pointOfClosedPoint X.hom z cl) (pointOfClosedPoint_comp X.hom z cl)
  have ht : t.left o = z := pointOfClosedPoint_apply X.hom z cl _
  have := leftShift_iso t
  let W := (leftShift t).left ⁻¹ᵁ U
  have inside (a : pt ⟶ X) (ha : z ∈ V a) : a.left o ∈ W := by
    change (a ≫ leftShift t).left o ∈ U
    rw [leftShift_point,← translate_point]
    change (rightTranslate a).left (t.left o) ∈ U
    rw [ht]
    exact ha
  exact ⟨W,aff.preimage _,hx.mem_open W.isOpen (inside a za),hy.mem_open W.isOpen (inside b zb)⟩

end
end ACSP.Inversion.ProjectivePair
