import ACSP.LineQuotient
import ACSP.RestrictedSymmetricSquare
import ACSP.PicardSystem

/-! # From the index theorem on the complementary power to the restricted bundles -/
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


variable {Y P Z : Over (Spec (CommRingCat.of k))} [GrpObj Z] [GrpObj P] [GrpObj Y]
    [IsProper Y.hom] [IsProper Z.hom] [IsReduced Y.left] [IsCommMonObj Y] [IsCommMonObj Z]
    {h : PowerTate W w S (Hamilton.action b ha hb (sig.diagonal m))}
    {s₀ : PrimeTate.Integral A q (polarization b (sig.diagonal m))}
    {C : Picard (q.integralRing w) P₀ A.matrix}

set_option maxHeartbeats 4500000
structure ComplementIndex (i : Fin 3 ⊕ Fin m) (Y : Over (Spec (CommRingCat.of k))) where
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
  system : PicardSystem Y.left Pic
  mumford : ∀ (N : Y.left.Modules) c, Nonempty (N ≅ system.rep c) → ∃ P : Polynomial ℝ,
    (∀ t : ℕ, P.eval (t : ℝ) = (data.χ (t • data.principal + c) : ℝ)) ∧
    (P.eval 0 ≠ 0 → ∀ j : ℕ, j ≠ positiveRoots P → Subsingleton (sheafCohomology N j))

attribute [local instance] ComplementIndex.ringR ComplementIndex.groupPic
variable (D : ComplementIndex (I := I) i Y)
    (sys : PicardSystem Z.left P₀)
    (p : P ⟶ Z) [IsMonHom p] (inc : Y ⟶ P) [IsMonHom inc]
    (back : P ⟶ Y) [IsMonHom back] (j : X ⟶ Z) [IsMonHom j] (r : Z ⟶ X) [IsMonHom r]
    (u : Multiplicative (I × Complement i → HamiltonCurve.Points k) ≃*
      (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Y))
    (U : Multiplicative ((Fin 3 ⊕ Fin m) × I → HamiltonCurve.Points k) ≃*
      (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ P))
    (V₀ : Multiplicative X₀ ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Z))

def ComplementIndex.restriction
    (positive : i ≠ .inl 0) (split : j ≫ r = 𝟙 X)
    (full : ∀ x, U (.ofAdd x) ≫ p = V₀ (.ofAdd (q.φ x)))
    (quot : translationQuotient p U W.subgroup)
    (pos : ∀ x, u (.ofAdd x) ≫ inc = U (.ofAdd (TateQuotient.insertOther i x)))
    (dropEq : ∀ x, U (.ofAdd x) ≫ back = u (.ofAdd (TateQuotient.dropFactor i x)))
    (proj : ∀ z, V₀ (.ofAdd z) ≫ r ≫ j =
      V₀ (.ofAdd (z - q.action w (q.projector ha hb b h i) z)))
    (natural : ∀ L, let g := factorColumns (complementPosition (I := I) i) W.index
      D.ρ (D.data.polar (sys.pullClass D.system (inc ≫ p).left L)) = gᴴ * A.matrix (C.hom L) * g) :
    LineQuotient (sig := sig) (ha := ha) (hb := hb) i h s₀ C X
      ((Scheme.Modules.pullback j.left).obj (sys.rep (C.bundle s₀.f))) where
  positive := positive
  Y := Y
  P := P
  Z := Z
  p := p
  inc := inc
  back := back
  j := j
  r := r
  split := split
  u := u
  U := U
  V₀ := V₀
  full := full
  quot := quot
  pos := pos
  dropEq := dropEq
  proj := proj
  R := D.R
  Pic := D.Pic
  incl := D.incl
  data := D.data
  ρ := D.ρ
  inj := D.inj
  compat := D.compat
  pull := sys.pullClass D.system (inc ≫ p).left
  natural := natural
  downstairs := sys.rep
  upstairs := D.system.rep
  classes L := (Scheme.Modules.pullbackComp inc.left p.left).app _ ≪≫
    sys.comparison D.system (inc ≫ p).left L
  restriction := Iso.refl _
  line := D.system.line
  mumford := D.mumford

end
end ACSP.Inversion.ProjectivePair.Cech
