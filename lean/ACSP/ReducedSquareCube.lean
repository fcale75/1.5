import ACSP.PrimeReducedProduct
import ACSP.PicardCubeRigidity

/-! # A morphism from X × X constant on both axes is constant when the square is reduced -/
namespace ACSP.Inversion.ProjectivePair.Cech.Rigidity
open AlgebraicGeometry CategoryTheory MonObj MonoidalCategory CartesianMonoidalCategory LocalFrameMap
noncomputable section
variable {k : Type} [Field k] [IsAlgClosed k]
    {X Y Z : Over (Spec (CommRingCat.of k))}
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
local notation "s" => IsLocalRing.closedPoint k
set_option maxHeartbeats 1900000

open CategoryTheory.Limits
variable [AlgebraicGeometry.IsReduced (X ⊗ X).left] [IsSeparated Z.hom] [LocallyOfFiniteType Z.hom]
    [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]

set_option backward.isDefEq.respectTransparency false in
theorem axes_of_reduced_square [GrpObj X] (F : X ⨯ X ⟶ Z) (z : pt ⟶ Z)
    (left : prod.lift (1 : X ⟶ X) (𝟙 X) ≫ F = toBase X ≫ z)
    (right : prod.lift (𝟙 X) (1 : X ⟶ X) ≫ F = toBase X ≫ z) :
    F = toBase _ ≫ z := by
  have : IsProper (X ⊗ X).hom := by
    change IsProper (pullback.fst X.hom X.hom ≫ X.hom)
    infer_instance
  let j : X ⊗ X ⟶ X ⨯ X := prod.lift (fst X X) (snd X X)
  let l : X ⨯ X ⟶ X ⊗ X := lift prod.fst prod.snd
  have e : l ≫ j = 𝟙 _ := by unfold j l; rw [prod.comp_lift,lift_fst,lift_snd,prod.lift_fst_snd]
  have functor (a b : pt ⟶ X) : lift a b ≫ j = prod.lift a b := by
    unfold j
    rw [prod.comp_lift,lift_fst,lift_snd]
  have base {Y : Over (Spec (CommRingCat.of k))} (x : pt ⟶ Y) :
      x ≫ toBase Y = 𝟙 pt := (comp_toBase x).trans (by ext1; rfl)
  have axis (b : pt ⟶ X) : lift 1 b ≫ j ≫ F = z := by
    rw [← Category.assoc,functor]
    have p := congrArg (fun g => b ≫ g) left
    simpa only [← Category.assoc,prod.comp_lift,comp_one,Category.comp_id,base,
      Category.id_comp] using p
  have eq : j ≫ F = toBase _ ≫ z := by
    apply ext_on_points isOpen_univ dense_univ
    intro x _
    let a := x ≫ fst X X
    let b := x ≫ snd X X
    have h : x = lift a b := by unfold a b; rw [← comp_lift,lift_fst_snd,Category.comp_id]
    rw [← Category.assoc x (toBase _),base,Category.id_comp,h]
    have p := congrArg (fun g => a ≫ g) (slice_constant (j ≫ F) 1 z axis b)
    change a ≫ lift (𝟙 X) (toBase X ≫ b) ≫ j ≫ F =
      a ≫ lift (𝟙 X) (toBase X ≫ 1) ≫ j ≫ F at p
    rw [← Category.assoc a,← Category.assoc a,comp_lift,comp_lift,Category.comp_id,
      ← Category.assoc a (toBase X) b,base,Category.id_comp,comp_one,comp_one] at p
    rw [p,← Category.assoc,functor]
    simpa only [← Category.assoc,prod.comp_lift,comp_one,Category.comp_id,base,
      Category.id_comp] using congrArg (fun g => a ≫ g) right
  have m := congrArg (fun g => l ≫ g) eq
  simpa only [← Category.assoc,e,Category.id_comp,comp_toBase] using m

end
end ACSP.Inversion.ProjectivePair.Cech.Rigidity

namespace ACSP.Inversion.ProjectivePair.Cech.PicardSystem
open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits MonObj LocalFrameMap
noncomputable section
variable {k A B C D E : Type} [Field k]
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D] [AddCommGroup E]
    {X Y Y' Z : Over (Spec (CommRingCat.of k))}
set_option maxHeartbeats 2100000
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))

variable (H : Poincare X) (P : PicardSystem X.left A)
    (S : PicardSystem (X ⨯ X).left B) (T : PicardSystem (X ⨯ X ⨯ X).left D)
    [GrpObj X]
local notation "p" => (prod.fst : X ⨯ X ⟶ X)
local notation "q" => (prod.snd : X ⨯ X ⟶ X)

variable [AlgebraicGeometry.IsReduced (X ⊗ X).left] [IsAlgClosed k] [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]

include H P in
theorem Poincare.base_of_reduced_square (d : D)
    (left : T.pullClass S (triple p 1 q).left d = 0)
    (right : T.pullClass S (triple p q 1).left d = 0) :
    ∃ b : B, d = S.pullClass T (prod.snd : X ⨯ X ⨯ X ⟶ X ⨯ X).left b := by
  obtain ⟨z,unique,zero⟩ := H.zero_parameter P S T
  obtain ⟨f,h,_⟩ := H.universal S T d
  have := H.sep
  have := H.lft
  have axis (g : X ⟶ X ⨯ X)
      (triv : T.pullClass S (prod.map (𝟙 X) g).left d = 0) :
      g ≫ f = toBase X ≫ z := by
    have m := h.change_base P S g
    rw [triv] at m
    exact unique _ m
  have eq : f = toBase _ ≫ z := by
    apply Rigidity.axes_of_reduced_square f z
    · apply axis
      have e : prod.map (𝟙 X) (prod.lift (1 : X ⟶ X) (𝟙 X)) = triple p 1 q := by
        apply prod.hom_ext
        · simp [triple]
        apply prod.hom_ext <;> simp [triple,comp_one]
      rwa [e]
    · apply axis
      have e : prod.map (𝟙 X) (prod.lift (𝟙 X) (1 : X ⟶ X)) = triple p q 1 := by
        apply prod.hom_ext
        · simp [triple]
        apply prod.hom_ext <;> simp [triple,comp_one]
      rwa [e]
  rw [eq] at h
  exact h.vertical zero

include H P in
theorem Poincare.faces_of_reduced_square : PicardSystem.faces S T := by
  intro d first left right
  obtain ⟨b,rfl⟩ := H.base_of_reduced_square P S T d left right
  let j := triple (1 : X ⨯ X ⟶ X) p q
  let m := (prod.snd : X ⨯ X ⨯ X ⟶ X ⨯ X)
  have id : j ≫ m = 𝟙 _ := by unfold j m triple; rw [prod.lift_snd,prod.lift_fst_snd]
  rw [← S.pull_comp T S,show j.left ≫ m.left = 𝟙 _ from congrArg Over.Hom.left id,
    S.pull_id] at first
  rw [first,map_zero]

end
end ACSP.Inversion.ProjectivePair.Cech.PicardSystem

