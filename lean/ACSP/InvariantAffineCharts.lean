import ACSP.OrbitOpenImmersion

/-! # An invariant affine neighbourhood of each orbit -/
namespace ACSP.FreeAction
open AlgebraicGeometry CategoryTheory Inversion.ProjectivePair.Cech
noncomputable section
variable {k G : Type} [Field k] [Group G]
local notation "S" => Spec (CommRingCat.of k)
local notation "pt" => Over.mk (𝟙 S)
variable {Y : Over (Spec (CommRingCat.of k))}
set_option maxHeartbeats 1600000

namespace FreeRightAction
variable (D : FreeRightAction G Y)

abbrev Chart := {U : Y.left.Opens // IsAffineOpen U ∧
    ∀ g : G, ∀ y : Y.left, (D.d g).left y ∈ U ↔ y ∈ U}

def meet [Y.left.IsSeparated] (U V : D.Chart) : D.Chart :=
  ⟨U.val ⊓ V.val,U.property.1.inf V.property.1,fun g y =>
    and_congr (U.property.2 g y) (V.property.2 g y)⟩

theorem chart_cover [Y.left.IsSeparated] [Finite G]
    (aff : ∀ y : Y.left, ∃ W : Y.left.Opens, IsAffineOpen W ∧ ∀ g, (D.d g).left y ∈ W)
    (y : Y.left) : ∃ U : D.Chart, y ∈ U.val := by
  obtain ⟨W,hW,hy⟩ := aff y
  let U := ⨅ g : G, (D.d g).left ⁻¹ᵁ W
  have mem (z : Y.left) : z ∈ U ↔ ∀ g, (D.d g).left z ∈ W := by
    change z ∈ (U : Set Y.left) ↔ _
    rw [show (U : Set Y.left) = _ from TopologicalSpace.Opens.coe_iInf
      (fun g => (D.d g).left ⁻¹ᵁ W),Set.mem_iInter]
    rfl
  refine ⟨⟨U,IsAffineOpen.iInf (fun g => ?_),fun g z => ?_⟩,(mem y).mpr hy⟩
  · have mul (g h : G) (eq : g*h = 1) : (D.d g).left ≫ (D.d h).left = 𝟙 Y.left := by
      rw [← Over.comp_left,← D.comp,eq,D.one,Over.id_left]
    have : IsIso (D.d g).left := ⟨(D.d g⁻¹).left,mul _ _ (mul_inv_cancel g),
      mul _ _ (inv_mul_cancel g)⟩
    exact hW.preimage _
  · rw [mem,mem]
    have e (a b : G) : (D.d b).left ((D.d a).left z) = (D.d (a*b)).left z := by
      rw [D.comp,Over.comp_left]
      rfl
    constructor
    · intro h b
      simpa only [e,mul_inv_cancel_left] using h (g⁻¹*b)
    · intro h b
      rw [e]
      exact h _

abbrev part (U : D.Chart) : Over S := Over.mk (U.val.ι ≫ Y.hom)

instance affine_part (U : D.Chart) : IsAffine (D.part U).left := U.property.1

def inc (U : D.Chart) : D.part U ⟶ Y := Over.homMk U.val.ι rfl

def act (U : D.Chart) (g : G) : D.part U ⟶ D.part U :=
  let f := U.val.ι ≫ (D.d g).left
  have h : Set.range f ⊆ Set.range U.val.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z,rfl⟩
    exact (U.property.2 g _).mpr z.property
  Over.homMk (IsOpenImmersion.lift U.val.ι f h) (by
    change _ ≫ U.val.ι ≫ Y.hom = U.val.ι ≫ Y.hom
    rw [← Category.assoc,IsOpenImmersion.lift_fac]
    exact (Category.assoc ..).trans (by rw [Over.w]))

theorem act_inc (U : D.Chart) (g : G) : D.act U g ≫ D.inc U = D.inc U ≫ D.d g := by
  ext1
  exact IsOpenImmersion.lift_fac ..

theorem inc_cancel (U : D.Chart) {T : Over S} (x y : T ⟶ D.part U)
    (e : x ≫ D.inc U = y ≫ D.inc U) : x = y := by
  ext1
  exact (cancel_mono U.val.ι).mp (congrArg Over.Hom.left e)

def restricted (U : D.Chart) : FreeRightAction G (D.part U) where
  d := D.act U
  one := D.inc_cancel U _ _ (by rw [D.act_inc,D.one,Category.comp_id,Category.id_comp])
  comp g h := D.inc_cancel U _ _ (by
    rw [D.act_inc,D.comp,Category.assoc,D.act_inc,← Category.assoc (D.act U g),D.act_inc,Category.assoc])
  free T _ x g eq := D.free T (x ≫ D.inc U) g (by
    rw [Category.assoc,← D.act_inc,← Category.assoc,eq])

variable {U V W : D.Chart}

abbrev incl (h : U ≤ V) : (D.part U).left ⟶ (D.part V).left :=
  Y.left.homOfLE (show U.val ≤ V.val from h)

theorem incl_ι (h : U ≤ V) : D.incl h ≫ V.val.ι = U.val.ι :=
  Y.left.homOfLE_ι _

theorem equivariant (h : U ≤ V) (g : G) :
    (D.act U g).left ≫ D.incl h = D.incl h ≫ (D.act V g).left := by
  have e (A : D.Chart) : (D.act A g).left ≫ A.val.ι = A.val.ι ≫ (D.d g).left :=
    congrArg Over.Hom.left (D.act_inc A g)
  rw [← cancel_mono V.val.ι,Category.assoc,D.incl_ι,e,Category.assoc,e,← Category.assoc,D.incl_ι]

end FreeRightAction
end
end ACSP.FreeAction
