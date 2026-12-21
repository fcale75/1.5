import ACSP.BundleRestrictionSquare
import ACSP.GroupSchemeOrigin
import ACSP.OddEtaleReduced
import ACSP.OddSplitComm

/-! # Geometric input for the complementary index of the full bundle -/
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
    {X : Over (Spec (CommRingCat.of k))} [GrpObj X] [IsProper X.hom] [IsReduced X.left]
variable {F I B V : Type} [Field F] [NumberField F] [IsTotallyReal F]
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

/-- The quotient of the full elliptic power, its factor maps, and the
identifications of classes and line bundles used in the index theorem. -/
structure QuotientGeometry (i : Fin 3 ⊕ Fin m)
    (h : PowerTate W w S (Hamilton.action b ha hb (sig.diagonal m)))
    (s₀ : PrimeTate.Integral A q (polarization b (sig.diagonal m)))
    (C : Picard O P₀ A.matrix) (X : Over (Spec (CommRingCat.of k))) [GrpObj X]
    (M : X.left.Modules) where
  positive : i ≠ .inl 0
  Y : Over (Spec (CommRingCat.of k))
  P : Over (Spec (CommRingCat.of k))
  Z : Over (Spec (CommRingCat.of k))
  [yg : GrpObj Y]
  [pg : GrpObj P]
  [zg : GrpObj Z]
  [yp : IsProper Y.hom]
  [zp : IsProper Z.hom]
  [yr : IsReduced Y.left]
  [yc : IsCommMonObj Y]
  [zc : IsCommMonObj Z]
  p : P ⟶ Z
  inc : Y ⟶ P
  back : P ⟶ Y
  j : X ⟶ Z
  r : Z ⟶ X
  [pm : IsMonHom p]
  [im : IsMonHom inc]
  [bm : IsMonHom back]
  [jm : IsMonHom j]
  [rm : IsMonHom r]
  split : j ≫ r = 𝟙 X
  u : Multiplicative (I × Complement i → HamiltonCurve.Points k) ≃*
    (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Y)
  U : Multiplicative ((Fin 3 ⊕ Fin m) × I → HamiltonCurve.Points k) ≃*
    (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ P)
  V₀ : Multiplicative X₀ ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Z)
  full : ∀ x, U (.ofAdd x) ≫ p = V₀ (.ofAdd (q.φ x))
  quot : translationQuotient p U W.subgroup
  pos : ∀ x, u (.ofAdd x) ≫ inc = U (.ofAdd (TateQuotient.insertOther i x))
  dropEq : ∀ x, U (.ofAdd x) ≫ back = u (.ofAdd (TateQuotient.dropFactor i x))
  proj : ∀ z, V₀ (.ofAdd z) ≫ r ≫ j =
    V₀ (.ofAdd (z - q.action w (q.projector ha hb b h i) z))
  R : Type
  Pic : Type
  [ringR : Ring R]
  [groupPic : AddCommGroup Pic]
  incl : Matrix (I × Complement i) (I × Complement i) ℤ →+* R
  data : PowerRR incl Pic
  ρ : R →+* Matrix (I × Complement i) (I × Complement i) Rational
  inj : Function.Injective ρ
  compat : ∀ T, ρ (incl T) =
    (algebraMap ℚ Rational).mapMatrix ((Int.castRingHom ℚ).mapMatrix T)
  pull : P₀ →+ Pic
  natural : ∀ L, let g := factorColumns (complementPosition (I := I) i) W.index
    ρ (data.polar (pull L)) = gᴴ * A.matrix (C.hom L) * g
  downstairs : P₀ → Z.left.Modules
  upstairs : Pic → Y.left.Modules
  classes : ∀ L, (Scheme.Modules.pullback inc.left).obj
    ((Scheme.Modules.pullback p.left).obj (downstairs L)) ≅ upstairs (pull L)
  restriction : M ≅ (Scheme.Modules.pullback j.left).obj (downstairs (C.bundle s₀.f))
  affine : ∀ (N : Y.left.Modules) c, Nonempty (N ≅ upstairs c) → affineAcyclic N
  mumford : ∀ (N : Y.left.Modules) c, Nonempty (N ≅ upstairs c) → ∃ P : Polynomial ℝ,
    (∀ t : ℕ, P.eval (t : ℝ) = (data.χ (t • data.principal + c) : ℝ)) ∧
    (P.eval 0 ≠ 0 → ∀ j : ℕ, j ≠ positiveRoots P → Subsingleton (sheafCohomology N j))

end
end ACSP.Inversion.ProjectivePair.Cech
