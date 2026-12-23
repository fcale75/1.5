import ACSP.LineAtlasCoordinates

/-! # Products of local coordinates glue when the transition functions multiply -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace LocalFrameMap
noncomputable section
variable {X : Scheme.{0}} {M N L : X.Modules} {U V T : X.Opens}
    {ι : Type} {W : ι → X.Opens}
set_option maxHeartbeats 320000

namespace LineAtlas
variable (A : LineAtlas M W) (B : LineAtlas N W) (C : LineAtlas L W)

def Multiply : Prop :=
  ∀ {i j : ι} {U : X.Opens} (a : U ≤ W i) (b : U ≤ W j),
    C.ratio a b = A.ratio a b * B.ratio a b

def localProduct {i : ι} (h : U ≤ W i) (x : Γ(M,U)) (y : Γ(N,U)) :=
  (A.coord h x * B.coord h y) • C.vector h

theorem product_res {i : ι} (h : U ≤ W i) (j : V ≤ U) (x : Γ(M,U)) (y : Γ(N,U)) :
    LocalFrameMap.res L j (localProduct A B C h x y) =
    localProduct A B C (j.trans h) (LocalFrameMap.res M j x) (LocalFrameMap.res N j y) := by
  unfold localProduct
  rw [A.coord_res h j,B.coord_res h j,← C.vector_res h j]
  unfold LocalFrameMap.res
  rw [L.map_smul,map_mul]

variable (p : Multiply A B C)
include p in
theorem product_change {i j : ι} (a : U ≤ W i) (b : U ≤ W j) (x : Γ(M,U)) (y : Γ(N,U)) :
    localProduct A B C a x y = localProduct A B C b x y := by
  unfold localProduct
  rw [A.coord_change a b,B.coord_change a b,← C.change a b,← mul_smul]
  rw [p a b]
  congr 1
  ac_rfl

variable (cov : Covers W)
include cov p in
theorem product_exists (x : Γ(M,U)) (y : Γ(N,U)) :
    ∃ z : Γ(L,U), ∀ (i : ι) (V : X.Opens) (h : V ≤ U) (a : V ≤ W i),
      LocalFrameMap.res L h z = localProduct A B C a (LocalFrameMap.res M h x) (LocalFrameMap.res N h y) := by
  apply assemble cov
  · exact fun i j V h a b => product_change A B C p a b _ _
  · intro i V h a T b
    rw [product_res,restrict_twice,restrict_twice]

def mul (cov : Covers W) (p : Multiply A B C) (x : Γ(M,U)) (y : Γ(N,U)) : Γ(L,U) :=
  (product_exists A B C p cov x y).choose

theorem mul_eq (x : Γ(M,U)) (y : Γ(N,U)) (h : V ≤ U) {i : ι} (a : V ≤ W i) :
    LocalFrameMap.res L h (mul A B C cov p x y) =
      localProduct A B C a (LocalFrameMap.res M h x) (LocalFrameMap.res N h y) :=
  (product_exists A B C p cov x y).choose_spec i V h a

theorem mul_res (h : V ≤ U) (x : Γ(M,U)) (y : Γ(N,U)) :
    mul A B C cov p (LocalFrameMap.res M h x) (LocalFrameMap.res N h y) = LocalFrameMap.res L h (mul A B C cov p x y) := by
  apply LineAtlas.ext cov
  intro i T b a
  rw [mul_eq A B C p cov _ _ b a,restrict_twice,restrict_twice,restrict_twice,mul_eq A B C p cov _ _ _ a]

end LineAtlas
end
end ACSP.Inversion.ProjectivePair.Cech
