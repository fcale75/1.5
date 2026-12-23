import ACSP.DihedralSquareRetract
import ACSP.DihedralAxisZeroScheme
import ACSP.DihedralTwistEuler

/-! # The divisor z = 0 and its copy of the first two factors -/
namespace ACSP.Arithmetic.Dihedral
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem
open Hermitian Hermitian.Form.UnitPair.Frame
noncomputable section
open scoped Classical
set_option maxHeartbeats 2100000
variable {k : Type} [Field k]
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
namespace CurvePower
open CurveSquare
variable {O : Type} [Ring O] {m : ℕ} (V : CurvePower k O (Fin 3 ⊕ Fin m))
local notation "J" => Fin 3 ⊕ Fin m
local notation "x₀" => (Sum.inl (0 : Fin 3) : Fin 3 ⊕ Fin m)
local notation "y₀" => (Sum.inl (1 : Fin 3) : Fin 3 ⊕ Fin m)
local notation "z₀" => (Sum.inl (2 : Fin 3) : Fin 3 ⊕ Fin m)
open SectionDivisor FirstPull

abbrev face : Scheme.{0} := pullback (V.p z₀).left (identityPoint V.E)

def faceMap : V.face ⟶ V.X.left :=
  pullback.fst (V.p z₀).left (identityPoint V.E)

instance face_closed : IsClosedImmersion V.faceMap := by
  have : IsClosedImmersion (identityPoint V.E ≫ V.E.hom) := by
    rw [identityPoint_over]
    infer_instance
  have : IsClosedImmersion (identityPoint V.E) := IsClosedImmersion.of_comp (identityPoint V.E) V.E.hom
  unfold faceMap
  infer_instance

theorem face_iff {Z : Scheme.{0}} (t : Z ⟶ V.X.left) :
    (∃ u, u ≫ identityPoint V.E = t ≫ (V.p z₀).left) ↔
    ∃ u, u ≫ V.faceMap = t := by
  constructor
  · rintro ⟨u,h⟩
    exact ⟨pullback.lift t u h.symm,pullback.lift_fst _ _ _⟩
  rintro ⟨u,rfl⟩
  exact ⟨u ≫ pullback.snd (V.p z₀).left (identityPoint V.E),by
    rw [Category.assoc,Category.assoc,faceMap,pullback.condition]⟩

theorem face_cut {L : V.E.left.Modules} {M : V.X.left.Modules}
    (i : (Scheme.Modules.pullback (V.p z₀).left).obj L ≅ M) {s : Γ(L,⊤)}
    (cut : CutsOut s (identityPoint V.E)) :
    CutsOut (L := M) ((alongSection i).app ⊤ s) V.faceMap := by
  intro Z t
  rw [composite_zero i s t,cut,V.face_iff]

theorem surface_in_face : ∃ u, u ≫ V.faceMap = V.surface.left := by
  apply (V.face_iff _).mp
  apply (over_origin V.E (V.surface ≫ V.p z₀)).mpr
  rw [V.surface_proj]
  rfl

def faceOver : Over.mk (V.faceMap ≫ V.X.hom) ⟶ V.X :=
  Over.homMk V.faceMap rfl

theorem face_zero : V.faceOver ≫ V.p z₀ = 1 :=
  (over_origin V.E _).mp ((V.face_iff V.faceMap).mpr ⟨𝟙 _,Category.id_comp _⟩)

theorem face_not_dominant {d : AbelianInvariants k}
    (law : AbelianLaws d) (one : d.dim V.E = 1) :
    ¬ IsDominant V.faceMap := by
  intro dom
  have eq : V.p z₀ = (1 : V.X ⟶ V.E) := by
    apply Over.OverMorphism.ext
    apply ext_of_isDominant_of_isSeparated V.E.hom
      ((Over.w (V.p z₀)).trans (Over.w (1 : V.X ⟶ V.E)).symm) V.faceMap
    exact congrArg Over.Hom.left (V.face_zero.trans (comp_one V.faceOver).symm)
  have e := axis_map V.p V.prod z₀ z₀
  rw [eq,comp_one,ite_eq_left rfl] at e
  have u := law.curve V.E one 1
  have v := law.curve V.E one 0
  rw [zpow_one,← e] at u
  rw [zpow_zero] at v
  norm_num at u v
  omega

end CurvePower
end
end ACSP.Arithmetic.Dihedral
