import ACSP.DihedralPointEquivariance

/-! # Pullback on the first cohomology of the structure sheaf -/
namespace ACSP.Inversion.ProjectivePair.Cech.FirstPull
open AlgebraicGeometry CategoryTheory Scheme.Modules LocalFrameMap BundleChain
noncomputable section
set_option maxHeartbeats 1900000
variable {k : Type} [Field k] {X Y Z : Scheme.{0}}
    {f : Y ⟶ X} {g : Z ⟶ Y} {h : Z ⟶ X}

theorem from_top (M : X.Modules) : FromOpen M ⊤ :=
  fun _ => bijective_res M inf_le_left (inf_top_eq _)

theorem unit_ext {M : X.Modules} {a b : functions X ⟶ M}
    (e : a.app ⊤ (constantOne ⊤) = b.app ⊤ (constantOne ⊤)) : a = b :=
  (universal (functions_frame ⊤) (from_top M)).1 e

def bySection {M : X.Modules} (s : Γ(M,⊤)) : functions X ⟶ M :=
  LocalFrameMap.lift (functions_frame ⊤) s (from_top M)

theorem bySection_one {M : X.Modules} (s : Γ(M,⊤)) :
    (bySection s).app ⊤ (constantOne ⊤) = s :=
  lift_val (functions_frame ⊤) s (from_top M)

def functionsMap (f : Y ⟶ X) : functions X ⟶ (pushforward f).obj (functions Y) :=
  bySection (M := (pushforward f).obj (functions Y)) (constantOne (⊤ : Y.Opens))

theorem map_one_section (f : Y ⟶ X) :
    (functionsMap f).app ⊤ (constantOne ⊤) = constantOne (⊤ : Y.Opens) :=
  bySection_one (M := (pushforward f).obj (functions Y)) _

theorem functions_id (X : Scheme.{0}) :
    functionsMap (𝟙 X) = (pushforwardId X).inv.app (functions X) :=
  unit_ext (map_one_section _)

theorem functions_chain (e : g ≫ f = h) :
    chain e (functionsMap f) (functionsMap g) = functionsMap h := by
  apply unit_ext
  change ((combineImages f e).hom.app (functions Z)).app ⊤
    ((functionsMap g).app ⊤ ((functionsMap f).app ⊤ (constantOne ⊤))) = _
  erw [map_one_section f,map_one_section g,combined_global,map_one_section h]

end
end ACSP.Inversion.ProjectivePair.Cech.FirstPull
