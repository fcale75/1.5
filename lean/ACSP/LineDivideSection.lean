import ACSP.LineSimpleZero

/-! # Global divisibility by the section cutting out the origin -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace
open ACSP.Arithmetic.HamiltonSplit LocalFrameMap RationalValue
noncomputable section
variable {k P : Type} [Field k] [Zero P] {X : Scheme.{0}} {U V : X.Opens}
    {p : X ⟶ Spec (CommRingCat.of k)} {r : P → (Spec (CommRingCat.of k) ⟶ X)}
    {M N L : X.Modules}
set_option maxHeartbeats 1800000

namespace PointFrames
variable (A : PointFrames p r M) (D : PointFrames p r N) (B : PointFrames p r L)
    (T : TensorPairing M N L) (u : Sections p N ⊤)

variable [AlgebraicGeometry.IsReduced X] [JacobsonSpace X]

include A in
theorem divide_global (zero : D.ZeroLocus u) (simple : D.DividesAtZero u)
    (s : Sections p L ⊤) :
    B.ev 0 (U := ⊤) trivial s = 0 ↔ ∃ t : Sections p M ⊤, T.mul ⊤ t u = s := by
  classical
  constructor
  · intro van
    obtain ⟨W,h,t,ht⟩ := divide_local A D B T u simple s van
    let c := fun x => D.ev x (U := ⊤) trivial u * (B.tensorScalar A D T x).val
    let f := fun x => if x = 0 then A.ev 0 h t else B.ev x (U := ⊤) trivial s / c x
    have calcVal (V : X.Opens) (a : Sections p M V)
        (eq : LocalFrameMap.res L le_top s = T.mul V a (LocalFrameMap.res N le_top u))
        (y : P) (hy : origin (r y) ∈ V) :
        B.ev y (U := ⊤) trivial s = A.ev y hy a * c y := by
      rw [← B.ev_restrict y (show V ≤ ⊤ from le_top) hy,eq,B.ev_tensor A D T,D.ev_restrict,mul_assoc]
    have nz (y : P) (ne : y ≠ 0) : c y ≠ 0 := mul_ne_zero (zero.2 y ne) (Units.ne_zero _)
    have rep : A.Represented f := by
      intro x
      by_cases e : x = 0
      · subst x
        refine ⟨W,h,t,fun y hy => ?_⟩
        by_cases ey : y = 0
        · subst y; exact (ite_eq_left rfl).symm
        · exact ((eq_div_iff (nz y ey)).mpr (calcVal W t ht y hy).symm).trans (ite_eq_right ey).symm
      obtain ⟨V,j,hv,fr⟩ := (D.ev_ne x (U := ⊤) trivial u).mp (zero.2 x e)
      have frame : LocalFrameMap.FrameOn N V (LocalFrameMap.res N j u) := by
        intro Z b
        unfold LocalFrameMap.res
        rw [SectionProduct.restrict_twice]
        exact fr Z b
      obtain ⟨a,ha⟩ := (T.frame _ frame).2 (LocalFrameMap.res L j s)
      refine ⟨V,hv,a,fun y hy => ?_⟩
      have ne : y ≠ 0 := by
        intro eq
        subst y
        exact ((D.ev_ne 0 (U := ⊤) trivial u).mpr ⟨V,j,hy,fr⟩) zero.1
      exact ((eq_div_iff (nz y ne)).mpr (calcVal V a ha.symm y hy).symm).trans (ite_eq_right ne).symm
    obtain ⟨v,hv⟩ := A.glue f rep
    refine ⟨v,B.eq_of_ev _ _ fun y hy => ?_⟩
    rw [B.ev_tensor A D T,hv,mul_assoc]
    change f y * c y = _
    by_cases ey : y = 0
    · subst y
      simp only [c,zero.1,zero_mul,mul_zero,van]
    · exact (congrArg (· * c y) (ite_eq_right ey)).trans (div_mul_cancel₀ _ (nz y ey))
  · rintro ⟨t,rfl⟩
    rw [B.ev_tensor A D T (U := ⊤) 0 trivial t u,zero.1,mul_zero,zero_mul]

end PointFrames
end
end ACSP.Inversion.ProjectivePair.Cech
