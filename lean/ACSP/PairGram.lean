import ACSP.UnitaryGram

/-!
# Unitary matrices over a split quadratic algebra

The two projections of a Hermitian Gram matrix are G and Gᵀ.
For a matrix with projections X and Y the two equations are
transposes of one another, so it suffices to test Xᵀ G Y = G.
-/
namespace ACSP.SplitUnitary
open Matrix
open scoped Matrix

variable {I P : Type*} [DecidableEq I] [Fintype I] [Field P]

def bar (P : Type*) [Field P] : P × P →+* P × P :=
  (RingEquiv.prodComm : P × P ≃+* P × P).toRingHom

def pair (X Y : Matrix I I P) : Matrix I I (P × P) :=
  Matrix.of fun i j => (X i j,Y i j)

def left : SpecialLinearGroup I (P × P) →* SpecialLinearGroup I P :=
  SpecialLinearGroup.map (RingHom.fst P P)

def right : SpecialLinearGroup I (P × P) →* SpecialLinearGroup I P :=
  SpecialLinearGroup.map (RingHom.snd P P)

theorem pair_det (X Y : SpecialLinearGroup I P) : (pair X.val Y.val).det = 1 := by
  apply Prod.ext
  · exact ((RingHom.fst P P).map_det _).trans X.property
  · exact ((RingHom.snd P P).map_det _).trans Y.property

def join (X Y : SpecialLinearGroup I P) : SpecialLinearGroup I (P × P) :=
  ⟨pair X.val Y.val,pair_det X Y⟩

theorem left_join (X Y : SpecialLinearGroup I P) : left (join X Y) = X := rfl
theorem right_join (X Y : SpecialLinearGroup I P) : right (join X Y) = Y := rfl

theorem projections {M N : SpecialLinearGroup I (P × P)}
    (l : left M = left N) (r : right M = right N) : M = N := by
  apply Subtype.ext
  ext i j
  · exact congrArg (fun X : SpecialLinearGroup I P => X.val i j) l
  · exact congrArg (fun X : SpecialLinearGroup I P => X.val i j) r

theorem pair_eq {M N : Matrix I I (P × P)} :
    M = N ↔ (RingHom.fst P P).mapMatrix M = (RingHom.fst P P).mapMatrix N ∧
      (RingHom.snd P P).mapMatrix M = (RingHom.snd P P).mapMatrix N := by
  refine ⟨fun h => by rw [h]; exact ⟨rfl,rfl⟩,?_⟩
  rintro ⟨l,r⟩
  ext i j
  · exact congrArg (fun X => X i j) l
  · exact congrArg (fun X => X i j) r

theorem pair_gram (G : Matrix I I P) (M : SpecialLinearGroup I (P × P)) :
    M.valᵀ * pair G Gᵀ * (bar P).mapMatrix M.val = pair G Gᵀ ↔
      (left M).valᵀ * G * (right M).val = G := by
  rw [pair_eq,map_mul,map_mul,map_mul,map_mul]
  change ((left M).valᵀ * G * (right M).val = G ∧
    (right M).valᵀ * Gᵀ * (left M).val = Gᵀ) ↔ _
  refine and_iff_left_of_imp fun h => ?_
  have e := congrArg Matrix.transpose h
  rwa [transpose_mul,transpose_mul,transpose_transpose,← Matrix.mul_assoc] at e

end ACSP.SplitUnitary
