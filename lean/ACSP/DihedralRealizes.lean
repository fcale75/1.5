import ACSP.DihedralBundleGroup
import ACSP.CechCompositeIso

/-! # Pullbacks from bundle isomorphisms, up to scalars -/
namespace ACSP.Arithmetic.Dihedral
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem
open Hermitian Hermitian.Form.UnitPair.Frame
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000

variable {k D O C : Type} [Field k] [DivisionRing D] [StarRing D]
    [Ring O] [StarRing O] [AddCommGroup C] {incl : OrderEmbedding O D} {m : ℕ}
    {B : PicardAction incl (Fin 3 ⊕ Fin m) C} (R : EllipticRows B)
    (U : PullbackSpaces B k) (d : AbelianInvariants k)
namespace ProductModel
variable {R U d} (G : ProductModel R U d)
local notation "J" => Fin 3 ⊕ Fin m
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
variable {Y : Type} [AddCommGroup Y] {n : ℕ}
open Scheme.Modules
variable {a b c : C} {f g : G.X ⟶ G.X}

def realizes {a b : C} (f : G.X ⟶ G.X) (s : U.space a →ₗ[k] U.space b) : Prop :=
  ∃ i : (Scheme.Modules.pullback f.left).obj (G.Q.rep a) ≅ G.Q.rep b,
    ∀ x, G.first b (s x) = FirstPull.linear (Over.w f) (alongSection i) (G.first a x)

theorem realizes_id (a : C) :
    G.realizes (𝟙 G.X) (LinearMap.id : U.space a →ₗ[k] U.space a) := by
  obtain ⟨i,hi⟩ := iso_of_lift ((pushforwardId G.X.left).inv.app (G.Q.rep a))
  refine ⟨i,fun x => ?_⟩
  change G.first a x = FirstPull.linear (Category.id_comp G.X.hom) (alongSection i) (G.first a x)
  rw [hi,FirstPull.linear_id]

theorem realizes_comp {s : U.space a →ₗ[k] U.space b} {t : U.space b →ₗ[k] U.space c}
    (hs : G.realizes f s) (ht : G.realizes g t) : G.realizes (g ≫ f) (t.comp s) := by
  obtain ⟨i,hi⟩ := hs
  obtain ⟨j,hj⟩ := ht
  refine ⟨compositeIso rfl i j,fun x => ?_⟩
  rw [LinearMap.comp_apply,hj,hi,← composite_along]
  exact (FirstPull.linear_chain (Over.w f) (Over.w g) (Over.w (g ≫ f)) rfl
    (alongSection i) (alongSection j) (G.first a x)).symm

theorem realizes_scalar {s t : U.space a →ₗ[k] U.space b}
    (hs : G.realizes f s) (ht : G.realizes f t) : ∃ u : kˣ, ∀ x, s x = u.val • t x := by
  obtain ⟨i,hi⟩ := hs
  obtain ⟨j,hj⟩ := ht
  have rat : (1 : pt ⟶ G.X).left ≫ G.X.hom = 𝟙 _ := Over.w _
  obtain ⟨u,hu⟩ := along_constant rat (G.Q.line b) j (alongSection i)
  have nz : u ≠ 0 := by
    intro h
    rw [h,PointImage.scalar_zero,Functor.map_zero,comp_zero] at hu
    exact LiftSquare.along_ne_zero rat (G.Q.line b) i hu
  refine ⟨Units.mk0 u nz,fun x => (G.first b).injective ?_⟩
  rw [_root_.map_smul,hi,hj,hu,FirstPull.linear_scalar]
  rfl

def projective : ProjectivePull (k := k) G.X U.space where
  over := G.realizes
  identity := G.realizes_id
  comp := G.realizes_comp
  scalar := G.realizes_scalar

end ProductModel
end
end ACSP.Arithmetic.Dihedral
