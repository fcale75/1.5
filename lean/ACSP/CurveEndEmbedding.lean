import ACSP.CurveEndRank

/-! # The ring of geometric endomorphisms in Hamilton's algebra -/
namespace ACSP.Arithmetic.HamiltonSplit.TateQuotient
open Inversion HamiltonCurve Hermitian.QuaternionModel.Hamilton ProjectivePair.Cech PicardSystem
open AlgebraicGeometry CategoryTheory MonObj Module
open scoped Classical Quaternion
noncomputable section
variable {k : Type} [Field k] [CharP k 2]
    {E : Over (Spec (CommRingCat.of k))} [GrpObj E]
    (u : Multiplicative (Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ E))
set_option maxHeartbeats 2400000

variable {u} {w : Omega k} {a b : Rational} {f g : AddMonoid.End (Points k)}

theorem curveEntry.add (h : curveEntry w f a) (h' : curveEntry w g b) :
    curveEntry w (f+g : AddMonoid.End (Points k)) (a+b) := by
  obtain ⟨n,hn,r,hr,u⟩ := h
  obtain ⟨m,hm,s,hs,v⟩ := h'
  refine ⟨n*m,mul_ne_zero hn hm,m • r + n • s,?_,fun x => ?_⟩
  · rw [map_add,map_nsmul,map_nsmul,hr,hs,smul_add,← mul_smul,← mul_smul,mul_comm m n]
  rw [map_add,map_nsmul,map_nsmul]
  change m • w.integral r x + n • w.integral s x = f _ + g _
  rw [← map_nsmul,← map_nsmul,u,v,← mul_smul,← mul_smul,mul_comm m n]

theorem curveEntry.mul (h : curveEntry w f a) (h' : curveEntry w g b) :
    curveEntry w (f*g : AddMonoid.End (Points k)) (a*b) := by
  obtain ⟨n,hn,r,hr,u⟩ := h
  obtain ⟨m,hm,s,hs,v⟩ := h'
  refine ⟨n*m,mul_ne_zero hn hm,r*s,?_,fun x => ?_⟩
  · rw [map_mul,hr,hs,smul_mul_assoc,mul_smul_comm,← mul_smul]
  rw [map_mul]
  change w.integral r (w.integral s x) = f (g _)
  rw [v,u,← map_nsmul,← mul_smul]

theorem curveEntry.int (w : Omega k) (n : ℤ) :
    curveEntry w (n : AddMonoid.End (Points k)) (n : Rational) := by
  refine ⟨1,one_ne_zero,n,by rw [map_intCast,one_smul],fun x => ?_⟩
  rw [map_intCast,one_smul]

variable [IsAlgClosed k] {C : Type} [AddCommGroup C] {R : PicardSystem E.left C}
    (O : OriginClass u R) (w : Omega k)
    (left : O.realizes w.left.endomorphism) (right : O.realizes w.right.endomorphism)
    (rank : Module.rank ℤ (curveEnd u) ≤ 4)

def curveEnd.embedding : curveEnd u →+* Rational where
  toFun f := (curveEnd.entry O w left right rank f).choose
  map_zero' := (curveEnd.entry O w left right rank 0).choose_spec.unique
    (by simpa using curveEntry.int w 0)
  map_one' := (curveEnd.entry O w left right rank 1).choose_spec.unique
    (by simpa using curveEntry.int w 1)
  map_add' f g := (curveEnd.entry O w left right rank _).choose_spec.unique
    ((curveEnd.entry O w left right rank f).choose_spec.add
      (curveEnd.entry O w left right rank g).choose_spec)
  map_mul' f g := (curveEnd.entry O w left right rank _).choose_spec.unique
    ((curveEnd.entry O w left right rank f).choose_spec.mul
      (curveEnd.entry O w left right rank g).choose_spec)

theorem curveEnd.embedding_entry (f : curveEnd u) :
    curveEntry w f.val (embedding O w left right rank f) :=
  (curveEnd.entry O w left right rank f).choose_spec

theorem curveEnd.embedding_injective [Algebra (ZMod 2) k] [Algebra.IsAlgebraic (ZMod 2) k] :
    Function.Injective (embedding O w left right rank) := by
  intro f g eq
  have h := embedding_entry O w left right rank f
  rw [eq] at h
  exact Subtype.ext (DFunLike.coe_injective (h.action (embedding_entry O w left right rank g)))

end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient
