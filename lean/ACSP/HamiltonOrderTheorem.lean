import ACSP.CurveFirstFactor
import ACSP.CurveLinearSeries
import ACSP.HamiltonKernelRanks
import ACSP.HamiltonEvaluationPull
import ACSP.CurveTracePairing
import ACSP.CurveDivisionAction
import ACSP.CurveOddTorsion
import ACSP.HamiltonThetaForm
import ACSP.HamiltonIntegralSections
import ACSP.CurveTateTransport

/-!
# Theorem A from the quotient of a power of the curve and the section action

The rational domain consists of units integral above two. At the
common compact level the action is by genuine automorphisms. Only
pullbacks of integral endomorphisms have to be supplied.
-/
namespace ACSP.Arithmetic
open Hermitian Hermitian.QuaternionModel Module Topology NumberField IsDedekindDomain Filter
open Matrix SplitUnitary Sp Sp.Parameter
open scoped Quaternion Matrix
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper

namespace HamiltonSplit

open Inversion Kernel TensorProduct
attribute [local instance] OddProduct.symplectic_topology Kernel.conjugation Kernel.conjugation_continuous

variable {F D W₀ : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] [CharZero D] [AddCommGroup W₀] [Module D W₀] [FiniteDimensional D W₀]
    {B : QuaternionModel F D} {H : Form D W₀} {σ : F →+* ℝ} {e : W₀} {a : F} {m : ℕ}
    (sig : Signature H σ e a) (norm : B.NormTheorem) (dim : 3 + m = finrank D W₀)
local notation "ρ" => isometryDiagonal sig norm dim

variable {k N Z : Type} [Field k] [AddCommGroup N] [Module k N] [AddCommGroup Z] [Module k Z]
    {E : Evaluation k N Z} {i : Fin 3 ⊕ Fin m}

variable {R T K U₀ L' J : Type} [CommRing R] [Algebra k R] [Group T] [Group K] [Group U₀] [Group L']
    [Fintype J] [DecidableEq J] [Nonempty J]
    {C : ThetaExtension R T K}
    {C' : ThetaExtension (R ⊗[k] R) U₀ L'}
    {T' K' : Type} [Group T'] [Group K'] {C'' : ThetaExtension (R ⊗[k] (R ⊗[k] R)) T' K'}
    {Y₀ : ThetaBaseChange C C' C''} {c : ℕ}

variable {U Y X M W : Type} [AddCommGroup U] [Module k U] [AddCommGroup Y] [Module k Y]
    [AddCommGroup X] [AddCommGroup M] [Module k M] [AddCommGroup W] [Module k W]
    {V : Inversion.Cover k} {Q : V.Square} {v : OddPlace F} {D₁ : Sections (k := k) v X Y U}
    {E' : Evaluation k M W} {t : M →ₗ[k] M}

variable [CharP k 2] [IsAlgClosed k]


open Hermitian.QuaternionModel.Hamilton Inversion.Integrality
variable {J₁ : Type} [Fintype J₁] [DecidableEq J₁]
    (ha : B.a = -1) (hb : B.b = -1) (b : Basis J₁ ℚ F)
    {O : Subring (Matrix ((Fin 3 ⊕ Fin m) × J₁) ((Fin 3 ⊕ Fin m) × J₁) Rational)}
local notation "α" => Hamilton.action b ha hb (Signature.diagonal sig m)
local notation "Δ" => domain O α

variable (full : Submodule.span ℚ
    (O : Set (Matrix ((Fin 3 ⊕ Fin m) × J₁) ((Fin 3 ⊕ Fin m) × J₁) Rational)) = ⊤)

local notation "S₀" => orderLevel ha hb b (Signature.diagonal sig m) O full c
local notation "small₀" => small_orderLevel ha hb b (Signature.diagonal sig m) O full c

set_option maxHeartbeats 3000000 in
theorem hamilton_order {X₀ : Type} [AddCommGroup X₀] {T₁ : TateLevels F (Fin 3 ⊕ Fin m) k Z X₀}
    (fg : Generated ρ)
    {B₀ : TatePower F (Fin 3 ⊕ Fin m) k ((Fin 3 ⊕ Fin m) × J₁)}
    (q : TateQuotient B₀ X₀) (same : T₁.q = q.component)
    (D₀ : PointAction T₁ S₀ α O)
    (proj : factorProjection J₁ i ∈ O)
    (P : T₁.EvaluationPulls S₀ E Δ) (pair : WeilPairings T₁)
    (geo : ∀ g a e h, Nonempty (D₀.Graph P g a e h))
    (ranks : T₁.Ranks)
    (ι : (R →ₐ[k] k) ↪ X₀) (killed : ∀ x, (2^c : ℕ) • ι x = 0)
    (perfect : Y₀.Perfect)
    (J₀ : OrderSections ha hb b (D₀.tests (q.coordinates T₁ same) full) small₀ P Y₀ J)
    (G : ExternalProduct
      ((orderTate ha hb b (D₀.tests (q.coordinates T₁ same) full) small₀ i proj P
        (pair_orderLevel ha hb b (sig.diagonal m) O full c pair) (D₀.geometry P geo)).action
        (form_dense (m := m) sig norm) J₀.basis).isogenies.operators
      D₁ Q E' t (T₁.level 1).space) :
    HamiltonAt S₀ i v ρ k := by
  exact hamilton_sections sig norm dim fg
    (orderTate ha hb b (D₀.tests (q.coordinates T₁ same) full) small₀ i proj P
      (pair_orderLevel ha hb b (sig.diagonal m) O full c pair) (D₀.geometry P geo))
    ranks q.isogeny ι killed perfect (J₀.geometry ha hb b) G

section
open scoped Classical
variable [Algebra (ZMod 2) k] [Algebra.IsAlgebraic (ZMod 2) k]
    {X₀ : Type} [AddCommGroup X₀] {T₁ : TateLevels F (Fin 3 ⊕ Fin m) k Z X₀}
    (w : HamiltonCurve.Omega k)
    (basis : OddPlace.IntegerBasis b)
    (q : TateQuotient ((PrimeTate.transport ha hb (HamiltonCurve.DivisionBasis.all_primes w) basis (HamiltonCurve.torsion_bound k)).power
      (Signature.diagonal sig m)) X₀)

local notation "factors" => PlaneTate.factors (PrimeTate.transport ha hb (HamiltonCurve.DivisionBasis.all_primes w) basis (HamiltonCurve.torsion_bound k)) (Signature.diagonal sig m)
  (TateQuotient.integralRing q w) (TateQuotient.full q w) c

local notation "S₁" => orderLevel ha hb b (Signature.diagonal sig m)
  (TateQuotient.integralRing q w) (TateQuotient.full q w) c
local notation "sm₁" => small_orderLevel ha hb b (Signature.diagonal sig m)
  (TateQuotient.integralRing q w) (TateQuotient.full q w) c

local notation "toWeil" => PrimeTate.pairing (Signature.diagonal sig m) b ha hb
  (HamiltonCurve.DivisionBasis.all_primes w) basis (HamiltonCurve.torsion_bound k) q

set_option maxHeartbeats 3000000 in
theorem hamilton_curve
    (fg : Generated ρ)
    (same : T₁.q = q.component)
    {P₀ : Type} [AddCommGroup P₀]
    (C₀ : SquareClass (q.integralRing w) P₀) (e₀ : ℕ)
    (pol : C₀.polar C₀.L = (2^e₀ : ℕ) • polarization b (sig.diagonal m))
    (L₀ : C₀.Functorial T₁ E (q.points (factors).power same).ev)
    (pair : PrimeTate.PowerPairing (Signature.diagonal sig m) b
      (HamiltonCurve.DivisionBasis.all_primes w) q T₁)
    (ι : (R →ₐ[k] k) ↪ X₀) (killed : ∀ x, (2^c : ℕ) • ι x = 0)
    (rr : T₁.RiemannRoch ι) (perfect : Y₀.Perfect)
    (J₀ : let tests := ((q.points (factors).power same).tests (q.coordinates T₁ same) (q.full w))
          OrderSections ha hb b tests sm₁
            (SquareClass.evaluation ha hb b tests C₀ e₀ pol L₀) Y₀ J)
    (series : LinearSeries k Y U (q.factorPoint ha hb b (factors).power i v))
    (G : let points := (q.points (factors).power same)
         let tests := points.tests (q.coordinates T₁ same) (q.full w)
         let P := SquareClass.evaluation ha hb b tests C₀ e₀ pol L₀
         let geo := SquareClass.geometry ha hb b tests C₀ e₀ pol points L₀
         ExternalProduct
           ((orderTate ha hb b tests sm₁ i (q.projection ha hb b (factors).power i) P
             (pair_orderLevel ha hb b (sig.diagonal m) (q.integralRing w) (q.full w) c
               (toWeil pair same)) (points.geometry P geo)).action
             (form_dense (m := m) sig norm) J₀.basis).isogenies.operators
           (series.sections (q.factorPoint_zero ha hb b (factors).power i v)) Q E' t (T₁.level 1).space) :
    HamiltonAt S₁ i v ρ k := by
  let points := (q.points (factors).power same)
  let tests := points.tests (q.coordinates T₁ same) (q.full w)
  let P := SquareClass.evaluation ha hb b tests C₀ e₀ pol L₀
  let geo := SquareClass.geometry ha hb b tests C₀ e₀ pol points L₀
  have ranks := rr.ranks b q c killed J₀.basis J₀.riemann_roch
  exact hamilton_order sig norm dim ha hb b (q.full w) fg q same
    points (q.projection ha hb b (factors).power i) P (toWeil pair same) geo
    ranks ι killed perfect J₀ G

end

end HamiltonSplit
end
end ACSP.Arithmetic
