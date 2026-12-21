import ACSP.ExtendPair
import ACSP.AlbertAxes

/-! # The two binary forms after changing the field -/
namespace ACSP.Cayley.Composition
open Module
noncomputable section

variable {F V K O : Type} [Field F] [NonAssocRing V] [Module F V] [StarRing V]
    [Field K] [NonAssocRing O] [Module K O] [StarRing O]
    [Nontrivial O]
    {M : Composition F V} {N : Composition K O} {σ : F →+* K} (e : Extension M N σ)


namespace Extension

omit [Nontrivial O] in
theorem anti {x y : V} (h : y*x = -(x*y)) : e.ι y * e.ι x = -(e.ι x * e.ι y) := by
  rw [← e.mul,← e.mul,h,map_neg]

def axes (A : Axes M) : Axes N where
  p := A.p.extend e
  q := A.q.extend e
  ii := e.anti A.ii
  ij := e.anti A.ij
  ji := e.anti A.ji
  jj := e.anti A.jj
  a := by rw [Pair.extend_fst]; exact (map_ne_zero σ).mpr A.a
  b := by rw [Pair.extend_snd]; exact (map_ne_zero σ).mpr A.b
  c := by rw [Pair.extend_fst]; exact (map_ne_zero σ).mpr A.c
  d := by rw [Pair.extend_snd]; exact (map_ne_zero σ).mpr A.d

end Extension

end
end ACSP.Cayley.Composition
