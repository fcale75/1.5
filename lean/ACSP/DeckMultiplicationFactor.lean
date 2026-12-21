import ACSP.DeckMorphismDescent
import ACSP.ProperPointMaps

/-! # Multiplication factors through an étale cover with translation fibres

The fibre over the origin's image need not be the fibre over the origin.
It suffices that the relation of lying in one fibre is translation invariant.
-/
namespace ACSP.Inversion.ProjectivePair.Cech.LocalFrameMap
open AlgebraicGeometry CategoryTheory MonObj
noncomputable section
variable {k : Type} [Field k] [IsAlgClosed k]
    {T Z : Over (Spec (CommRingCat.of k))} [GrpObj T] (f : T ⟶ Z)
local notation "S" => Spec (CommRingCat.of k)
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))

def translationFibres : Prop :=
  ∀ x y : pt ⟶ T, x ≫ f = y ≫ f → ∀ a : pt ⟶ T, (a*x) ≫ f = (a*y) ≫ f

def deckSubgroup : Subgroup (pt ⟶ T) where
  carrier := {a | rightTranslate a ≫ f = f}
  one_mem' := by rw [Set.mem_ofPred_eq,translate_one,Category.id_comp]
  mul_mem' := by
    intro a b ha hb
    change rightTranslate a ≫ f = f at ha
    change rightTranslate b ≫ f = f at hb
    change rightTranslate (a*b) ≫ f = f
    rw [translate_mul,Category.assoc,hb,ha]
  inv_mem' := by
    intro a ha
    change rightTranslate a ≫ f = f at ha
    change rightTranslate a⁻¹ ≫ f = f
    exact (congrArg (rightTranslate a⁻¹ ≫ ·) ha).symm.trans (by
      rw [← Category.assoc,← translate_mul,inv_mul_cancel,translate_one,Category.id_comp])

variable [IsProper T.hom] [IsProper Z.hom] [IsReduced T.left]

omit [IsReduced T.left] [IsProper Z.hom] in
theorem finiteDeck [IsFinite f.left] : Finite (deckSubgroup f) := by
  let t : S := IsLocalRing.closedPoint k
  let z := ((1 : pt ⟶ T) ≫ f).left t
  let W := f.left ⁻¹' {z}
  have : Finite W := Set.finite_coe_iff.mpr (f.left.finite_preimage_singleton z)
  let e : deckSubgroup f → W := fun a => ⟨a.val.left t, by
    have h : rightTranslate a.val ≫ f = f := a.property
    have eq := congrArg (fun v => (1 : pt ⟶ T) ≫ v) h
    simp only [← Category.assoc,translate_point,_root_.one_mul] at eq
    exact congrArg (fun y : pt ⟶ Z => y.left t) eq⟩
  refine Finite.of_injective e ?_
  intro a b h
  apply Subtype.ext
  ext1
  exact ext_of_apply_closedPoint_eq T.hom (Over.w _) (Over.w _) (congrArg Subtype.val h)

def coverTranslations [Etale f.left] (rigid : translationFibres f) :
    Translations f.left (deckSubgroup f) := by
  let d (g : deckSubgroup f) := (rightTranslate g.val).left
  have over (g : deckSubgroup f) : d g ≫ f.left = f.left :=
    congrArg (fun u : T ⟶ Z => u.left) (show rightTranslate g.val ≫ f = f from g.property)
  refine ⟨d,over,congrArg Over.Hom.left translate_one,fun g h =>
    congrArg Over.Hom.left (translate_mul g.val h.val),?_⟩
  intro K _ _ x y eq
  apply geometric_transitivity Z.hom d over _ x y eq
  intro u v hu same
  have hv := hu
  rw [← Category.assoc,same,Category.assoc,Over.w] at hv
  rw [Over.w] at hu
  let a : pt ⟶ T := Over.homMk u hu
  let b : pt ⟶ T := Over.homMk v hv
  have ab : a ≫ f = b ≫ f := by ext1; exact same
  have mem : a⁻¹ * b ∈ deckSubgroup f := by
    change rightTranslate (a⁻¹ * b) ≫ f = f
    apply proper_ext
    intro z
    rw [← Category.assoc,translate_point,← _root_.mul_assoc]
    simpa only [inv_mul_cancel_right] using (rigid a b ab (z*a⁻¹)).symm
  refine ⟨⟨_,mem⟩,?_⟩
  exact congrArg (fun t : pt ⟶ T => t.left)
    (show a ≫ rightTranslate (a⁻¹*b) = b by rw [translate_point,mul_inv_cancel_left])

theorem multiplication_factors [IsCommMonObj T] [IsFinite f.left] [Etale f.left]
    [Surjective f.left] (rigid : translationFibres f) :
    ∃ (n : ℕ) (_ : 0 < n) (g : Z ⟶ T), f ≫ g = (𝟙 T)^n := by
  have := finiteDeck f
  let n := Nat.card (deckSubgroup f)
  let u := (𝟙 T)^n
  have fixed (a : deckSubgroup f) : rightTranslate a.val ≫ u = u := by
    have kill : a.val^n = 1 := congrArg Subtype.val (pow_card_eq_one' (x := a))
    rw [show u = (𝟙 T)^n from rfl,comp_pow,Category.comp_id,rightTranslate,
      mul_pow,← comp_pow,kill,comp_one,_root_.mul_one]
  obtain ⟨v,hv⟩ := (coverTranslations f rigid).descends u.left
    (fun a => congrArg Over.Hom.left (fixed a))
  have w : v ≫ T.hom = Z.hom := by
    apply (cancel_epi f.left).mp
    rw [← Category.assoc,hv,Over.w,Over.w]
  exact ⟨n,Nat.card_pos,Over.homMk v w,by ext1; exact hv⟩

end
end ACSP.Inversion.ProjectivePair.Cech.LocalFrameMap
