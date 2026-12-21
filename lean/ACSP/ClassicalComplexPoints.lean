import ACSP.LineRationalValue
import Mathlib.Analysis.Complex.Basic

/-! # The classical topology on complex points from regular functions -/
namespace ACSP.Picard.ComplexGeometry
open AlgebraicGeometry CategoryTheory TopologicalSpace
open ACSP.Inversion.ProjectivePair.Cech (origin)
open ACSP.Inversion.ProjectivePair.Cech.RationalValue
noncomputable section
local notation "S" => Spec (CommRingCat.of ℂ)
variable {X Y Z : Over (S)}
set_option maxHeartbeats 1200000

structure Point (X : Over (S)) where
  hom : Over.mk (𝟙 (S)) ⟶ X

def basic (U : X.left.Opens) (f : Γ(X.left,U)) (V : Set ℂ) : Set (Point X) :=
  {p | ∃ h : origin p.hom.left ∈ U, value p.hom.left h f ∈ V}

def subbasis (X : Over (S)) : Set (Set (Point X)) :=
  {W | ∃ (U : X.left.Opens) (f : Γ(X.left,U)) (V : Set ℂ), IsOpen V ∧ W = basic U f V}

scoped instance classicalTopology (X : Over (S)) : TopologicalSpace (Point X) :=
  generateFrom (subbasis X)

theorem basic_open (U : X.left.Opens) (f : Γ(X.left,U)) {V : Set ℂ} (h : IsOpen V) :
    IsOpen (basic (X := X) U f V) :=
  isOpen_generateFrom_of_mem ⟨U,f,V,h,rfl⟩

theorem zariski_open (U : X.left.Opens) :
    IsOpen {p : Point X | origin p.hom.left ∈ U} := by
  convert basic_open (X := X) U 0 (isOpen_univ : IsOpen (Set.univ : Set ℂ)) using 1
  ext p
  exact ⟨fun h => ⟨h,Set.mem_univ _⟩,fun h => h.choose⟩

def mapPoint (f : X ⟶ Y) (p : Point X) : Point Y := ⟨p.hom ≫ f⟩

theorem inverse_image (f : X ⟶ Y) (U : Y.left.Opens) (a : Γ(Y.left,U)) (V : Set ℂ) :
    mapPoint f ⁻¹' basic U a V = basic (f.left ⁻¹ᵁ U) (f.left.app U a) V := by
  ext p
  have eq (h : origin (p.hom.left ≫ f.left) ∈ U) :
      value p.hom.left (U := f.left ⁻¹ᵁ U) h (f.left.app U a) =
      value (p.hom.left ≫ f.left) h a := by
    unfold value
    rw [Scheme.Hom.comp_appLE,Category.assoc]
    rfl
  constructor
  · rintro ⟨h,hv⟩
    exact ⟨h,(eq h).symm ▸ hv⟩
  · rintro ⟨h,hv⟩
    exact ⟨h,(eq h) ▸ hv⟩

def analyticMap (f : X ⟶ Y) : C(Point X,Point Y) where
  toFun := mapPoint f
  continuous_toFun := by
    apply continuous_generateFrom_iff.mpr
    rintro W ⟨U,a,V,h,rfl⟩
    rw [inverse_image]
    exact basic_open _ _ h

theorem ident (X : Over (S)) : analyticMap (𝟙 X) = ContinuousMap.id _ := by
  ext p
  change Point.mk (p.hom ≫ 𝟙 X) = p
  rw [Category.comp_id]

theorem composition (f : X ⟶ Y) (g : Y ⟶ Z) :
    (analyticMap g).comp (analyticMap f) = analyticMap (f ≫ g) := by
  ext p
  change Point.mk ((p.hom ≫ f) ≫ g) = Point.mk (p.hom ≫ f ≫ g)
  rw [Category.assoc]

end
end ACSP.Picard.ComplexGeometry
