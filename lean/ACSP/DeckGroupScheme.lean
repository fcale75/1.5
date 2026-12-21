import ACSP.DeckClosedPoints
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp

/-! # Translation by the kernel on rational points of a group scheme -/
namespace ACSP.Inversion.ProjectivePair.Cech.LocalFrameMap
open AlgebraicGeometry CategoryTheory MonObj
noncomputable section

variable {S : Scheme.{0}} {X Y : Over S} [GrpObj X] [GrpObj Y]
    (f : Y ⟶ X) [IsMonHom f] {G : Type} [Group G]

local notation "pt" => Over.mk (𝟙 S)

def onPoints : (pt ⟶ Y) →* (pt ⟶ X) where
  toFun x := x ≫ f
  map_one' := one_comp f
  map_mul' x y := mul_comp x y f

def toBase (Y : Over S) : Y ⟶ pt := Over.homMk Y.hom (Category.comp_id _)

omit [GrpObj Y] in
theorem comp_toBase {Z : Over S} (x : Z ⟶ Y) : x ≫ toBase Y = toBase Z := by
  ext1
  exact Over.w x

def rightTranslate (g : pt ⟶ Y) : Y ⟶ Y := 𝟙 Y * (toBase Y ≫ g)

theorem translate_point (x g : pt ⟶ Y) : x ≫ rightTranslate g = x * g := by
  have e : x ≫ toBase Y = 𝟙 pt := (comp_toBase x).trans (by ext1; rfl)
  rw [rightTranslate,comp_mul,Category.comp_id,← Category.assoc,e,Category.id_comp]

theorem translate_over (g : pt ⟶ Y) (hg : onPoints f g = 1) :
    rightTranslate g ≫ f = f := by
  change g ≫ f = 1 at hg
  rw [rightTranslate,mul_comp,Category.id_comp,Category.assoc,hg,comp_one,_root_.mul_one]

theorem translate_one : rightTranslate (1 : pt ⟶ Y) = 𝟙 Y := by
  rw [rightTranslate,comp_one,_root_.mul_one]

theorem translate_mul (g h : pt ⟶ Y) :
    rightTranslate (g*h) = rightTranslate g ≫ rightTranslate h := by
  unfold rightTranslate
  rw [comp_mul,comp_mul,Category.comp_id,← Category.assoc,comp_toBase,_root_.mul_assoc]

theorem translate_fiber (φ : G →* (pt ⟶ Y)) (ker : φ.range = (onPoints f).ker)
    (x y : pt ⟶ Y) (h : x ≫ f = y ≫ f) : ∃ g, x ≫ rightTranslate (φ g) = y := by
  have eq : onPoints f x = onPoints f y := h
  have e : x⁻¹ * y ∈ φ.range := by
    rw [ker,MonoidHom.mem_ker,map_mul,map_inv,eq,inv_mul_cancel]
  obtain ⟨g,hg⟩ := e
  exact ⟨g, by rw [translate_point,hg,mul_inv_cancel_left]⟩

end
end ACSP.Inversion.ProjectivePair.Cech.LocalFrameMap
