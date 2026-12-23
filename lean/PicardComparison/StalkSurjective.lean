import Transitions

/-! # Reconstructing a stalk line bundle with the prescribed transition functions -/
namespace ACSP.Inversion.ProjectivePair.Cech.StalkLines
open AlgebraicGeometry CategoryTheory TopologicalSpace LocalFrameMap
open OAI.NumberTheory.Transcendence
noncomputable section
set_option maxHeartbeats 1100000
variable {X : Scheme.{0}} {M : X.Modules} {U V : X.Opens}
variable {W : X → X.Opens} (A : LineAtlas M W) (inside : ∀ x, x ∈ W x)
attribute [local instance] LineClassGroup.group

def rawAtlas (inside : ∀ x, x ∈ W x) : LineBundle.Atlas X.𝒪 where
  Frame x u := ∃ i, x ∈ W i ∧ u = coordinates A inside i
  eventually := by
    rintro x u ⟨i,hx,rfl⟩
    filter_upwards [(W i).isOpen.mem_nhds hx] with y hy
    exact ⟨i,hy,rfl⟩
  cover x := ⟨_,x,inside x,rfl⟩
  compat := by
    rintro x _ _ ⟨i,hi,rfl⟩ ⟨j,hj,rfl⟩
    apply X.regAt_𝒪.mpr
    refine ⟨W j ⊓ W i,⟨hj,hi⟩,A.ratio (i := j) (j := i) inf_le_left inf_le_right,?_⟩
    intro y hy
    let u := coordinates A inside
    change (((u i)⁻¹).val y * (u j).val y : X.Os y) = _
    apply cancel (u i) y
    rw [coordinate_change A inside (i := j) (j := i) inf_le_left inf_le_right y hy]
    change ((↑((u i)⁻¹) * (u j).val * (u i).val : X.Raw) y) = (u j).val y
    rw [mul_comm _ (u i).val, Units.mul_inv_cancel_left]

theorem realize (l : locallyFreeOne M) : ∃ L : X.Line, Nonempty (bundle L ≅ M) := by
  choose D hx e he using l
  let B : LineAtlas M D := ⟨e,he⟩
  let C := rawAtlas B hx
  let L : X.Line := C.line
  let u := coordinates B hx
  have reg : ∀ i, L.RegOn (D i) (u i).val := by
    intro i x h
    exact C.regAt_line (u := u i) ⟨i,h,rfl⟩
  refine ⟨L,LineAtlas.iso_of_ratio (atlas L u reg) B (fun x => ⟨x,hx x⟩) ?_⟩
  intro i j T a b
  apply X.germOs_ext
  intro x h
  exact cancel (u j) x ((ratio L u reg a b x h).trans (coordinate_change B hx a b x h).symm)

theorem toClasses_surjective (P : PicardFunctor) (X : Scheme.{0}) :
    Function.Surjective (toClasses P X) := by
  intro m
  obtain ⟨N,l,rfl⟩ := (P.pic X).onto m
  obtain ⟨L,h⟩ := realize l
  refine ⟨X.pic L,?_⟩
  rw [toClasses_pic]
  exact ((P.pic X).iso _ _ (line L) l).mpr h

end
end ACSP.Inversion.ProjectivePair.Cech.StalkLines
