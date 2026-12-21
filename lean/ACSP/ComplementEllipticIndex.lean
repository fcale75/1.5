import ACSP.CoordinatePullbacks
import ACSP.ComplementIndex

/-! # The complementary index comparison on the original power -/
namespace ACSP.Inversion.ProjectivePair.Cech
open scoped Classical
open AlgebraicGeometry CategoryTheory NumberField Module MonObj
open Hermitian Hermitian.QuaternionModel
noncomputable section
open LocalFrameMap Index Hermitian.QuaternionModel.Hamilton
open scoped Quaternion Matrix
open ACSP.Inversion.Integrality
open ACSP.Arithmetic.HamiltonSplit

variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k]
    {X : Over (Spec (CommRingCat.of k))} [GrpObj X]
variable {F I B V : Type} [Field F] [NumberField F]
    [Fintype I] [DecidableEq I] [DivisionRing B] [StarRing B] [Algebra F B]
    [AddCommGroup V] [Module B V] {H : Form B V} {σ : F →+* ℝ} {e : V} {a : F}
    {m : ℕ}

variable {X₀ X₁ P₀ H₀ : Type}
    [AddCommGroup X₀] [AddCommGroup X₁] [AddCommGroup P₀] [AddCommGroup H₀]
    {W : TatePower F (Fin 3 ⊕ Fin m) k ((Fin 3 ⊕ Fin m) × I)}
    {q : TateQuotient W X₀}
    [CharZero B] [Algebra (ZMod 2) k] [Algebra.IsAlgebraic (ZMod 2) k]
    {B₀ : QuaternionModel F B} {ha : B₀.a = -1} {hb : B₀.b = -1}
    {w : HamiltonCurve.Omega k} {sig : Signature H σ e a}
    {S : Choices B₀ (sig.diagonal m)} {b : Basis I ℚ F} {i : Fin 3 ⊕ Fin m}
    {A : DualMaps F (Fin 3 ⊕ Fin m) k X₀ X₁ H₀
      (Matrix ((Fin 3 ⊕ Fin m) × I) ((Fin 3 ⊕ Fin m) × I) Rational)}
    {O : Subring (Matrix ((Fin 3 ⊕ Fin m) × I) ((Fin 3 ⊕ Fin m) × I) Rational)}


variable {Y P Z : Over (Spec (CommRingCat.of k))} [GrpObj Z] [GrpObj P] [GrpObj Y]
    {h : PowerTate W w S (Hamilton.action b ha hb (sig.diagonal m))}
    {s₀ : PrimeTate.Integral A q (polarization b (sig.diagonal m))}
    {C : Picard (q.integralRing w) P₀ A.matrix}

set_option maxHeartbeats 4500000
attribute [local instance] ComplementIndex.ringR ComplementIndex.groupPic
open CategoryTheory.Limits TateQuotient HamiltonCurve PicardSystem CurveMap

variable {E : Over (Spec (CommRingCat.of k))} [GrpObj E]
    {u : Multiplicative (Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ E)}
    {D : Type} [AddCommGroup D] {R : PicardSystem E.left D} {origin : OriginClass u R}
    {v : Multiplicative X₀ ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Z)}
    (sys : PicardSystem Z.left P₀) (D₀ : ComplementIndex (I := I) i Y)
    (U : Multiplicative ((Fin 3 ⊕ Fin m) × I → Points k) ≃*
      (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ P))
    (p : P ⟶ Z) [IsMonHom p] (inc : Y ⟶ P) [IsMonHom inc]
    (y : I × Complement i → (Y ⟶ E)) [∀ l, IsMonHom (y l)]
    (part : IsLimit (Fan.mk (f := fun _ : I × Complement i => E) Y y))

omit [IsAlgClosed k] [Algebra (ZMod 2) k] [Algebra.IsAlgebraic (ZMod 2) k] in
theorem ComplementIndex.coordinates
    (polar : coordinatePullbacks q w v sys origin (fun a => A.matrix (C.hom a)))
    (full : ∀ x, U (.ofAdd x) ≫ p = v (.ofAdd (q.φ x)))
    (insert : ∀ x, labels u y part (.ofAdd x) ≫ inc = U (.ofAdd (insertOther i x)))
    (entries : ∀ b, polarMatrix origin D₀.system w (CurveMap.axis y part) b
      (D₀.ρ (D₀.data.polar b))) (a : P₀) :
    let g := factorColumns (complementPosition (I := I) i) W.index
    D₀.ρ (D₀.data.polar (sys.pullClass D₀.system (inc ≫ p).left a)) =
      gᴴ * A.matrix (C.hom a) * g := by
  refine polar D₀.system (CurveMap.axis y part) (inc ≫ p) (complementPosition i)
    ?_ (fun b => D₀.ρ (D₀.data.polar b)) entries a
  intro j x
  rw [← Category.assoc,on_axis,← Category.assoc,insert,other_single,full]
  rfl

end
end ACSP.Inversion.ProjectivePair.Cech
