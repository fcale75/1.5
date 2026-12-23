import StalkProducts

/-! # Every invertible sheaf comes from a line bundle on stalks

Choose one frame near each point x. In the stalk at x record the
coordinates of every other local frame in that chosen basis.
-/
namespace ACSP.Inversion.ProjectivePair.Cech.StalkLines
open AlgebraicGeometry CategoryTheory TopologicalSpace LocalFrameMap
open OAI.NumberTheory.Transcendence
noncomputable section
set_option maxHeartbeats 1100000
variable {X : Scheme.{0}} {M : X.Modules} {U V : X.Opens}
variable {W : X → X.Opens} (A : LineAtlas M W) (inside : ∀ x, x ∈ W x)
open scoped Classical

def transition (i j x : X) (hi : x ∈ W i) (hj : x ∈ W j) : X.Os x :=
  X.germOs (W i ⊓ W j) x ⟨hi,hj⟩ (A.ratio inf_le_left inf_le_right)

theorem transition_on {i j : X} (a : U ≤ W i) (b : U ≤ W j) (x : X) (hx : x ∈ U) :
    transition A i j x (a hx) (b hx) = X.germOs U x hx (A.ratio a b) := by
  unfold transition
  have eq := A.ratio_res (i := i) (j := j) (U := W i ⊓ W j) inf_le_left inf_le_right (le_inf a b)
  rw [show A.ratio a b = _ from eq,X.germOs_res]

theorem transition_comp (i j k x : X) (hi : x ∈ W i) (hj : x ∈ W j) (hk : x ∈ W k) :
    transition A i j x hi hj * transition A j k x hj hk = transition A i k x hi hk := by
  let T := (W i ⊓ W j) ⊓ W k
  have hx : x ∈ T := ⟨⟨hi,hj⟩,hk⟩
  have a : T ≤ W i := inf_le_left.trans inf_le_left
  have b : T ≤ W j := inf_le_left.trans inf_le_right
  have c : T ≤ W k := inf_le_right
  rw [transition_on A a b x hx,transition_on A b c x hx,transition_on A a c x hx,← map_mul]
  exact congrArg (X.germOs T x hx) (A.coord_change b c (A.vector a)).symm

theorem transition_one (i x : X) (hi : x ∈ W i) : transition A i i x hi hi = 1 := by
  rw [transition_on A le_rfl le_rfl x hi]
  have e : A.ratio (i := i) (j := i) le_rfl le_rfl = 1 := by
    simpa only [LineAtlas.ratio,one_smul] using A.read_smul (i := i) le_rfl 1
  rw [e,map_one]

def coordinates (inside : ∀ x, x ∈ W x) (i : X) : X.Rawˣ where
  val x := if h : x ∈ W i then transition A i x x h (inside x) else 1
  inv x := if h : x ∈ W i then transition A x i x (inside x) h else 1
  val_inv := by
    funext x
    by_cases h : x ∈ W i
    · simp only [Pi.mul_apply,dite_eq_left h,transition_comp,transition_one,Pi.one_apply]
    · simp [h]
  inv_val := by
    funext x
    by_cases h : x ∈ W i
    · simp only [Pi.mul_apply,dite_eq_left h,transition_comp,transition_one,Pi.one_apply]
    · simp [h]

theorem coordinate_change {i j : X} (a : U ≤ W i) (b : U ≤ W j) (x : X) (hx : x ∈ U) :
    X.germOs U x hx (A.ratio a b) * (coordinates A inside j).val x =
      (coordinates A inside i).val x := by
  rw [← transition_on A a b x hx]
  simp only [coordinates,dite_eq_left (a hx),dite_eq_left (b hx),transition_comp]

end
end ACSP.Inversion.ProjectivePair.Cech.StalkLines
