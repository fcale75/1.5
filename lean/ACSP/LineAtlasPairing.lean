import ACSP.LineAtlasBijection

/-! # A tensor product from multiplication of transition functions -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace LocalFrameMap
noncomputable section
variable {X : Scheme.{0}} {M N L : X.Modules} {U V T : X.Opens}
    {ι : Type} {W : ι → X.Opens}
set_option maxHeartbeats 320000

namespace LineAtlas
variable (A : LineAtlas M W) (B : LineAtlas N W) (C : LineAtlas L W)

def pairing (cov : Covers W) (p : Multiply A B C) : TensorPairing M N L where
  mul U := LinearMap.mk₂ Γ(X,U) (fun x y => mul A B C cov p x y)
    (by
      intro x x' y
      apply LineAtlas.ext cov
      intro i V h a
      rw [map_add,mul_eq A B C p cov _ _ h a,mul_eq A B C p cov _ _ h a,
        mul_eq A B C p cov _ _ h a]
      simp only [localProduct,map_add,add_mul,add_smul])
    (by
      intro r x y
      apply LineAtlas.ext cov
      intro i V h a
      rw [mul_eq A B C p cov _ _ h a]
      change _ = LocalFrameMap.res L h (r • mul A B C cov p x y)
      have e := mul_eq A B C p cov x y h a
      unfold LocalFrameMap.res at e ⊢
      rw [M.map_smul,L.map_smul,e]
      simp only [localProduct,map_smul,smul_eq_mul,mul_assoc,mul_smul])
    (by
      intro x y y'
      apply LineAtlas.ext cov
      intro i V h a
      rw [map_add,mul_eq A B C p cov _ _ h a,mul_eq A B C p cov _ _ h a,
        mul_eq A B C p cov _ _ h a]
      simp only [localProduct,map_add,mul_add,add_smul])
    (by
      intro r x y
      apply LineAtlas.ext cov
      intro i V h a
      rw [mul_eq A B C p cov _ _ h a]
      change _ = LocalFrameMap.res L h (r • mul A B C cov p x y)
      have e := mul_eq A B C p cov x y h a
      unfold LocalFrameMap.res at e ⊢
      rw [N.map_smul,L.map_smul,e]
      simp only [localProduct,map_smul,smul_eq_mul,mul_left_comm (A.coord a _),mul_smul])
  natural h x y := mul_res A B C p cov h x y
  frame _ h := mul_bijective A B C p cov h

def product (S : TensorPairing M N L) : LineAtlas L W where
  e i := S.mul _ (A.e i) (B.e i)
  basis i := PointFrames.product_frame S (A.basis i) (B.basis i)

theorem product_vector (S : TensorPairing M N L) {i : ι} (h : U ≤ W i) :
    (A.product B S).vector h = S.mul U (A.vector h) (B.vector h) :=
  (S.natural h _ _).symm

theorem product_ratio (S : TensorPairing M N L) : Multiply A B (A.product B S) := by
  intro i j U a b
  change (A.product B S).coord b ((A.product B S).vector a) = _
  rw [A.product_vector,← A.change a b,← B.change a b,
    map_smul (S.mul U),LinearMap.smul_apply,map_smul (S.mul U (A.vector b)),← mul_smul,← A.product_vector B S b]
  exact (A.product B S).read_smul b _

end LineAtlas
end
end ACSP.Inversion.ProjectivePair.Cech
