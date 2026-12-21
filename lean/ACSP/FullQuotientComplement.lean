import ACSP.LatticeComplement
import ACSP.SummandQuotientMap
import ACSP.ProjectedLatticeKernel

/-! # Obtaining the complementary index by restriction from the full quotient -/
namespace ACSP.Inversion.ProjectivePair.Cech
open scoped Classical
open AlgebraicGeometry CategoryTheory NumberField Module MonObj
open Hermitian Hermitian.QuaternionModel
noncomputable section
variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k]
    {X Y : Over (Spec (CommRingCat.of k))} [GrpObj X] [GrpObj Y]
    [IsProper X.hom] [IsProper Y.hom] [IsCommMonObj Y]
    [IsReduced X.left] [IsReduced Y.left] {o : X.left} {s : X.left ⟶ X.left}
    (M : X.left.Modules) (D : Atlas X.left s o)

open LocalFrameMap Index Hermitian.QuaternionModel.Hamilton
open scoped Quaternion Matrix
open ACSP.Inversion.Integrality
open ACSP.Arithmetic.HamiltonSplit
variable {L : X.left.Modules}

variable {F I B V : Type} [Field F] [NumberField F] [IsTotallyReal F]
    [Fintype I] [DecidableEq I] [DivisionRing B] [StarRing B] [Algebra F B]
    [AddCommGroup V] [Module B V] {H : Form B V} {σ : F →+* ℝ} {e : V} {a : F}
    {m : ℕ}

variable [IsAffineHom (Limits.pullback.diagonal (Limits.terminal.from X.left))]

set_option maxHeartbeats 2200000 in
def ComplementPullback.of_quotient
    {sig : Signature H σ e a} {b : Basis I ℚ F} {i : Fin 3 ⊕ Fin m}
    (sq : TensorSquare L M) (positive : i ≠ .inl 0)
    {P Z : Over (Spec (CommRingCat.of k))} [GrpObj P] [GrpObj Z] [IsProper Z.hom]
    (p : P ⟶ Z) [IsMonHom p] (inc : Y ⟶ P) [IsMonHom inc] (back : P ⟶ Y) [IsMonHom back]
    (j : X ⟶ Z) (r : Z ⟶ X) [IsMonHom r] (split : j ≫ r = 𝟙 X)
    (u : Multiplicative (I × Index.Complement i → HamiltonCurve.Points k) ≃*
      (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Y))
    (localVan : affineAcyclic ((Scheme.Modules.pullback (inc ≫ p ≫ r).left).obj M))
    {X₀ X₁ P₀ H₀ : Type}
    [AddCommGroup X₀] [AddCommGroup X₁] [AddCommGroup P₀] [AddCommGroup H₀]
    {W : TatePower F (Fin 3 ⊕ Fin m) k ((Fin 3 ⊕ Fin m) × I)}
    {q : TateQuotient W X₀}
    [CharZero B] [Algebra (ZMod 2) k] [Algebra.IsAlgebraic (ZMod 2) k]
    {B₀ : QuaternionModel F B} (ha : B₀.a = -1) (hb : B₀.b = -1)
    {w : HamiltonCurve.Omega k} {S : Choices B₀ (sig.diagonal m)}
    (h : PowerTate W w S (Hamilton.action b ha hb (sig.diagonal m)))
    (U : Multiplicative ((Fin 3 ⊕ Fin m) × I → HamiltonCurve.Points k) ≃*
      (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ P))
    (V₀ : Multiplicative X₀ ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Z))
    (full : ∀ x, U (.ofAdd x) ≫ p = V₀ (.ofAdd (q.φ x)))
    (quot : translationQuotient p U W.subgroup)
    (pos : ∀ x, u (.ofAdd x) ≫ inc = U (.ofAdd (TateQuotient.insertOther i x)))
    (dropEq : ∀ x, U (.ofAdd x) ≫ back = u (.ofAdd (TateQuotient.dropFactor i x)))
    (proj : ∀ z, V₀ (.ofAdd z) ≫ r ≫ j =
      V₀ (.ofAdd (z - q.action w (q.projector ha hb b h i) z)))
    (source : oddEtale Y) (target : oddEtale X)
    {A : DualMaps F (Fin 3 ⊕ Fin m) k X₀ X₁ H₀
      (Matrix ((Fin 3 ⊕ Fin m) × I) ((Fin 3 ⊕ Fin m) × I) Rational)}
    {O : Subring (Matrix ((Fin 3 ⊕ Fin m) × I) ((Fin 3 ⊕ Fin m) × I) Rational)}
    (s₀ : PrimeTate.Integral A q (polarization b (sig.diagonal m))) (C : Picard O P₀ A.matrix)
    {R Pic : Type} [Ring R] [AddCommGroup Pic]
    {incl : Matrix (I × Complement i) (I × Complement i) ℤ →+* R}
    (data : PowerRR incl Pic)
    (ρ : R →+* Matrix (I × Complement i) (I × Complement i) Rational)
    (inj : Function.Injective ρ)
    (compat : ∀ U, ρ (incl U) =
      (algebraMap ℚ Rational).mapMatrix ((Int.castRingHom ℚ).mapMatrix U))
    (pull : P₀ →+ Pic)
    (natural : ∀ L, let g := factorColumns (complementPosition (I := I) i) W.index
      ρ (data.polar (pull L)) = gᴴ * A.matrix (C.hom L) * g)
    (bundle : Y.left.Modules → Pic → Prop)
    (fourth : bundle ((Scheme.Modules.pullback (inc ≫ p ≫ r).left).obj M) (pull (C.bundle s₀.f)))
    (mumford : ∀ N C, bundle N C → ∃ P : Polynomial ℝ,
      (∀ t : ℕ, P.eval (t : ℝ) = (data.χ (t • data.principal + C) : ℝ)) ∧
      (P.eval 0 ≠ 0 → ∀ j : ℕ, j ≠ positiveRoots P → Subsingleton (sheafCohomology N j))) :
    ComplementPullback X.hom M D sig b i := by
  let e₀ := q.action w (q.projector ha hb b h i)
  let v := summandEquiv V₀ e₀ j r split proj
  let ins := TateQuotient.insertOther (J := I) (k := k) i
  let g := q.otherMap ha hb b h i
  have eq (y) : (g y).val = q.φ (ins y) := rfl
  have onP := summand_on_points V₀ e₀ j r split proj U u p inc q.φ ins g full pos eq
  have sqr := summand_square V₀ e₀ j r split proj U u p inc q.φ ins g full pos eq
  have left : inc ≫ back = 𝟙 Y := by
    apply proper_ext
    intro y
    obtain ⟨x,rfl⟩ := u.surjective y
    have e := pos x.toAdd
    change u x ≫ inc = _ at e
    rw [← Category.assoc,e,dropEq,TateQuotient.drop_insert,Category.comp_id]
    rfl
  have desc : translationQuotient (inc ≫ p ≫ r) u (W.subgroup.comap ins) := by
    refine translationQuotient.restrict p _ inc back j left sqr U u ?_ quot
    intro z hz
    exact ⟨_,q.projected_kernel ha hb b h i z hz,dropEq z⟩
  exact ComplementPullback.of_lattice M D sq positive (inc ≫ p ≫ r) u localVan ha hb h
    v onP desc source target s₀ C data ρ inj compat pull natural bundle fourth mumford

end
end ACSP.Inversion.ProjectivePair.Cech
