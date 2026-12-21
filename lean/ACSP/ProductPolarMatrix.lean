import ACSP.CurveRationalEntry
import ACSP.PicardOriginDegree

/-! # Polarization entries relative to the product of elliptic curves

For entry (i,j), translate in coordinate j and restrict the difference
to coordinate i. Identify the resulting degree-zero class by the origin. -/
namespace ACSP.Arithmetic.HamiltonSplit.TateQuotient
open Inversion HamiltonCurve Hermitian.QuaternionModel.Hamilton Matrix
open AlgebraicGeometry CategoryTheory MonObj ProjectivePair.Cech PicardSystem LocalFrameMap
open scoped Classical Quaternion
noncomputable section
variable {k A C D L : Type} [Field k] [CharP k 2]
    [AddCommGroup A] [AddCommGroup C] [AddCommGroup D]
    {E Y Z : Over (Spec (CommRingCat.of k))} [GrpObj E] [GrpObj Y] [GrpObj Z]
    {u : Multiplicative (Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ E)}
    {R : PicardSystem E.left C} (O : OriginClass u R)
    (P : PicardSystem Z.left A) (Q : PicardSystem Y.left D)
    (w : Omega k)
set_option maxHeartbeats 2200000

def axisDifference (a : A) (s t : E ⟶ Z) (x : Points k) : C :=
  P.pullClass R s.left
    (P.pullClass P (rightTranslate (u (.ofAdd x) ≫ t)).left a - a)

def polarMatrix (axis : L → (E ⟶ Z)) (a : A) (M : Matrix L L Rational) : Prop :=
  ∀ i j, ∃ f : Points k → Points k,
    (∀ x, axisDifference (u := u) (R := R) P a (axis i) (axis j) x = O.delta (f x)) ∧
    curveEntry w f (M i j)

variable {O P Q w}

theorem polarMatrix.unique [IsAlgClosed k] {axis : L → (E ⟶ Z)} {a : A}
    {M N : Matrix L L Rational}
    (m : polarMatrix O P w axis a M) (n : polarMatrix O P w axis a N) : M = N := by
  apply Matrix.ext
  intro i j
  obtain ⟨f,hf,ef⟩ := m i j
  obtain ⟨g,hg,eg⟩ := n i j
  have eq : f = g := funext fun x => O.injective ((hf x).symm.trans (hg x))
  rw [eq] at ef
  exact ef.unique eg

omit [CharP k 2] in
theorem axisDifference_pull (u : Multiplicative (Points k) ≃*
    (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ E))
    (R : PicardSystem E.left C) (P : PicardSystem Z.left A) (Q : PicardSystem Y.left D)
    (a : A) (s t : E ⟶ Y) (p : Y ⟶ Z) [IsMonHom p] (x : Points k) :
    axisDifference (u := u) (R := R) Q (P.pullClass Q p.left a) s t x =
    axisDifference (u := u) (R := R) P a (s ≫ p) (t ≫ p) x := by
  rw [axisDifference,axisDifference,← P.pull_comp Q Q,← Over.comp_left,
    translate_natural,Category.assoc,Over.comp_left,P.pull_comp P Q,← map_sub,
    ← P.pull_comp Q R,Over.comp_left]

theorem polarMatrix.pull {axis : L → (E ⟶ Z)} {a : A} {M : Matrix L L Rational}
    (m : polarMatrix O P w axis a M) (Q : PicardSystem Y.left D)
    {T : Type} (β : T → (E ⟶ Y)) (p : Y ⟶ Z) [IsMonHom p] (idx : T → L)
    (comm : ∀ i, β i ≫ p = axis (idx i)) :
    polarMatrix O Q w β (P.pullClass Q p.left a) (M.submatrix idx idx) := by
  intro i j
  obtain ⟨f,h,e⟩ := m (idx i) (idx j)
  refine ⟨f,fun x => ?_,e⟩
  rw [axisDifference_pull,comm,comm,h]

end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient
