import ACSP.QuotientKillFirst
import ACSP.QuotientSelectedFactor
import ACSP.KernelFactorIsogeny

/-! # The isogeny from the selected power to the geometric kernel -/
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


open CategoryTheory.Limits Projection
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
local notation "K₀" => equalizer G.r (1 : G.Z ⟶ X)

variable {T : Over (Spec (CommRingCat.of k))} [GrpObj T] [IsProper T.hom] [IsReduced T.left]
variable (uT : Multiplicative (I → HamiltonCurve.Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ T))
    (incT : T ⟶ G.P)
    (posT : ∀ x, uT (.ofAdd x) ≫ incT = G.U (.ofAdd (TateQuotient.insertSelected i x)))

omit [AlgebraicGeometry.IsReduced X.left] [IsTotallyReal F] in
include uT posT in
theorem selected_killed : (incT ≫ G.p) ≫ G.r = 1 := by
  apply proper_ext
  intro x
  obtain ⟨y,rfl⟩ := uT.surjective x
  change uT (.ofAdd y.toAdd) ≫ (incT ≫ G.p) ≫ G.r = _
  rw [Category.assoc,← Category.assoc (uT _),posT,← Category.assoc,G.full,comp_one]
  exact G.kill_first (q.selectedMap ha hb b h i y.toAdd)

omit [AlgebraicGeometry.IsReduced X.left] [IsProper X.hom] [IsTotallyReal F] [IsProper T.hom] [IsReduced T.left] in
include uT posT in
theorem selected_onto (z : pt ⟶ K₀) :
    ∃ t : pt ⟶ T, t ≫ incT ≫ G.p = z ≫ inclusion G.r := by
  let e₀ := q.action w (q.projector ha hb b h i)
  obtain ⟨x,rfl⟩ := (points_bijective G.r G.j G.V₀ e₀ G.kill_first G.proj).2 z
  obtain ⟨y,rfl⟩ := q.selectedMap_onto ha hb b h i x
  refine ⟨uT (.ofAdd y),?_⟩
  rw [← Category.assoc,posT,G.full,liftPoint_inc]
  rfl

omit [AlgebraicGeometry.IsReduced X.left] [IsTotallyReal F] in
include uT posT in
theorem selected_isogeny [IsMonHom incT] [IsCommMonObj G.P] [IsProper G.P.hom] [IsReduced G.P.left]
    [IsReduced G.Z.left] (backT : G.P ⟶ T) [IsMonHom backT] (left : incT ≫ backT = 𝟙 T)
    (source : oddEtale T) (target : ∀ n : ℕ, Odd n → Etale (multiplyKernel G.r n).left) :
    let f := (incT ≫ G.p) ≫ first G.r G.j G.split
    IsFinite f.left ∧ Etale f.left ∧ Surjective f.left := by
  let n := W.index * W.index
  have odd : Odd n := W.bounds.choose_spec.odd.mul W.bounds.choose_spec.odd
  obtain ⟨g,eq⟩ := quotient_return G.p G.U (n := n) G.quot (fun _ hz => W.bounds.choose_spec.killed hz)
  refine isogeny_to_kernel G.r G.j G.split (incT ≫ G.p) (G.selected_killed uT incT posT)
    (G.selected_onto uT incT posT) (g ≫ backT) ?_ (source n odd) (target n odd)
  rw [Category.assoc,← Category.assoc G.p,eq,pow_comp,Category.id_comp,comp_pow,left]

end QuotientGeometry
end
end ACSP.Inversion.ProjectivePair.Cech
