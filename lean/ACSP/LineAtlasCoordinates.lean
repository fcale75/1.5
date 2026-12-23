import ACSP.LineAtlasGlue

/-! # Coordinates and transition functions of an invertible sheaf -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace LocalFrameMap
noncomputable section
variable {X : Scheme.{0}} {M N L : X.Modules} {U V T : X.Opens}
    {ι : Type} {W : ι → X.Opens}
set_option maxHeartbeats 320000

structure LineAtlas (M : X.Modules) (W : ι → X.Opens) where
  e : ∀ i, Γ(M,W i)
  basis : ∀ i, LocalFrameMap.FrameOn M (W i) (e i)

namespace LineAtlas
variable (A : LineAtlas M W)

def vector {i : ι} (h : U ≤ W i) := LocalFrameMap.res M h (A.e i)

theorem vector_res {i : ι} (h : U ≤ W i) (j : V ≤ U) :
    LocalFrameMap.res M j (A.vector h) = A.vector (j.trans h) := restrict_twice _ _ _

def coord {i : ι} (h : U ≤ W i) : Γ(M,U) ≃ₗ[Γ(X,U)] Γ(X,U) :=
  (TensorFrame.trivialize _ (A.basis i U h)).symm

theorem expansion {i : ι} (h : U ≤ W i) (x : Γ(M,U)) :
    A.coord h x • A.vector h = x := (A.coord h).symm_apply_apply x

theorem read_smul {i : ι} (h : U ≤ W i) (c : Γ(X,U)) :
    A.coord h (c • A.vector h) = c := (A.coord h).apply_symm_apply c

theorem coord_res {i : ι} (h : U ≤ W i) (j : V ≤ U) (x : Γ(M,U)) :
    A.coord (j.trans h) (LocalFrameMap.res M j x) = X.presheaf.map (homOfLE j).op (A.coord h x) := by
  obtain ⟨a,rfl⟩ := (A.basis i U h).2 x
  change A.coord (j.trans h) (LocalFrameMap.res M j (a • A.vector h)) =
    X.presheaf.map _ (A.coord h (a • A.vector h))
  rw [A.read_smul]
  unfold LocalFrameMap.res
  rw [M.map_smul]
  exact (congrArg (A.coord (j.trans h)) (congrArg
    (fun y => X.presheaf.map (homOfLE j).op a • y) (A.vector_res h j))).trans (A.read_smul _ _)

def ratio {i j : ι} (a : U ≤ W i) (b : U ≤ W j) := A.coord b (A.vector a)

theorem change {i j : ι} (a : U ≤ W i) (b : U ≤ W j) :
    A.ratio a b • A.vector b = A.vector a := A.expansion b _

theorem coord_change {i j : ι} (a : U ≤ W i) (b : U ≤ W j) (x : Γ(M,U)) :
    A.coord b x = A.coord a x * A.ratio a b := by
  calc
    A.coord b x = A.coord b (A.coord a x • A.vector a) := by rw [A.expansion]
    _ = _ := map_smul (A.coord b) _ _

theorem ratio_res {i j : ι} (a : U ≤ W i) (b : U ≤ W j) (h : V ≤ U) :
    A.ratio (h.trans a) (h.trans b) = X.presheaf.map (homOfLE h).op (A.ratio a b) := by
  unfold ratio
  rw [← A.vector_res a h,A.coord_res]

end LineAtlas
end
end ACSP.Inversion.ProjectivePair.Cech
