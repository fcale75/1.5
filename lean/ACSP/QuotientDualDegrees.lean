import ACSP.FullQuotientEuler
import ACSP.CoverDegreeDescent

/-! # Degree of the homomorphism attached to a class on the quotient -/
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
namespace QuotientGeometry

attribute [local instance] yg pg zg yp zp yr yc pm im bm jm rm ringR groupPic

variable {h : PowerTate W w S (Hamilton.action b ha hb (sig.diagonal m))}
    {s₀ : PrimeTate.Integral A q (polarization b (sig.diagonal m))}
    {C : Picard (q.integralRing w) P₀ A.matrix} {M : X.left.Modules}
    (G : QuotientGeometry (sig := sig) (ha := ha) (hb := hb) i h s₀ C X M)

open OddCohomology
set_option maxHeartbeats 2500000



attribute [local instance] FullPower.ringR FullPower.groupPic
variable (Q : FullPower G) {Y : Over (Spec (CommRingCat.of k))} [GrpObj Y]
    (v : Multiplicative X₁ ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Y))

/-- Realize the maps associated to Picard classes in the dual abelian
variety Y. The dual of the quotient is expressed using the principal
polarization of the original elliptic power. Degrees extend by zero
on maps that are not isogenies. -/
structure DualDegrees (Q : FullPower G)
    (v : Multiplicative X₁ ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Y)) where
  associated : P₀ → (G.Z ⟶ Y)
  action : ∀ a z, G.V₀ (.ofAdd z) ≫ associated a = v (.ofAdd (A.ev (C.hom a) z))
  dual : Y ⟶ G.P
  endo : Q.R → (G.P ⟶ G.P)
  adjoint : ∀ a, endo (Q.data.polar (Q.pull a)) = G.p ≫ associated a ≫ dual
  degree : (G.Z ⟶ Y) → ℕ
  length : degreeByKernel degree
  middle : (G.P ⟶ Y) → ℕ
  power : (G.P ⟶ G.P) → ℕ
  agree : ∀ u, power (endo u) = Q.data.δ u
  positive : 0 < Q.mumford.degree G.p
  pre : ∀ g : G.Z ⟶ Y, IsMonHom g → middle (G.p ≫ g) = Q.mumford.degree G.p * degree g
  post : ∀ g : G.P ⟶ Y, IsMonHom g → power (g ≫ dual) = middle g * Q.mumford.degree G.p

variable {G Q v} (R : DualDegrees G Q v)

omit [IsProper X.hom] [AlgebraicGeometry.IsReduced X.left] [IsTotallyReal F] in
theorem DualDegrees.hom [IsProper Y.hom] [AlgebraicGeometry.IsReduced G.Z.left]
    (a : P₀) : IsMonHom (R.associated a) :=
  SquareZero.hom_of_labels G.V₀ v _ (A.ev (C.hom a)) (R.action a)

omit [IsProper X.hom] [AlgebraicGeometry.IsReduced X.left] [IsTotallyReal F] in
theorem DualDegrees.scale [IsProper Y.hom] [AlgebraicGeometry.IsReduced G.Z.left] (a : P₀) :
    Q.data.δ (Q.data.polar (Q.pull a)) =
      Q.mumford.degree G.p * R.degree (R.associated a) * Q.mumford.degree G.p := by
  have := R.hom a
  rw [← R.agree,R.adjoint,← Category.assoc,R.post _ (by infer_instance),R.pre _ (R.hom a)]

omit [IsProper X.hom] [AlgebraicGeometry.IsReduced X.left] [IsTotallyReal F] in
theorem DualDegrees.multiple [IsProper Y.hom] [AlgebraicGeometry.IsReduced G.Z.left]
    (a : P₀) (r : ℕ) : R.associated (r • a) = (R.associated a)^r := by
  apply proper_ext
  intro x
  obtain ⟨z,rfl⟩ := G.V₀.surjective x
  change G.V₀ (.ofAdd z.toAdd) ≫ _ = G.V₀ (.ofAdd z.toAdd) ≫ _
  rw [R.action,comp_pow,R.action,map_nsmul,map_nsmul,AddMonoidHom.nsmul_apply,
    ofAdd_nsmul,map_pow]

omit [IsProper X.hom] [AlgebraicGeometry.IsReduced X.left] [IsTotallyReal F] in
theorem DualDegrees.rr [IsProper Y.hom] [AlgebraicGeometry.IsReduced G.Z.left]
    (D : SelectedGeometry G) (a : P₀) (L : G.Z.left.Modules)
    (line : locallyFreeOne L) (iso : Nonempty (L ≅ G.downstairs a))
    (nonzero : Q.mumford.euler L ≠ 0) :
    kernelLength (R.associated a) ((Q.mumford.euler L)^2) :=
  R.length.of_square _ (R.hom a) nonzero
    (Q.mumford.degree_square G.p (G.full_cover D) R.positive L line (Q.pull a)
      ⟨(Scheme.Modules.pullback G.p.left).mapIso iso.some ≪≫ Q.classes a⟩ _ (R.scale a))

end QuotientGeometry
end
end ACSP.Inversion.ProjectivePair.Cech
