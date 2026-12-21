import ACSP.PrimeRestriction
import ACSP.CechCopies
import ACSP.SquareProduct
import ACSP.HamiltonCocycles
import ACSP.PrimeSectionProducts
import ACSP.LocalEmbedding
import ACSP.EmbeddingPrime

/-!
# Theorem A from a common projective model and finite theta lifts

The geometric hypotheses at the higher levels are on the original
line bundle pulled back by a rational prime. They are independent of
the local Schrödinger models and of the choice of place above that prime.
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
    (sig : Signature H σ e a) (dim : 3 + m = finrank D W₀)


variable {k N Z : Type} [Field k] [AddCommGroup N] [Module k N] [AddCommGroup Z] [Module k Z]
    {E : Evaluation k N Z} {i : Fin 3 ⊕ Fin m}

variable {R T K U₀ L' J : Type} [CommRing R] [Algebra k R] [Group T] [Group K] [Group U₀] [Group L']
    [Fintype J] [DecidableEq J] [Nonempty J]
    {C : ThetaExtension R T K}
    {C' : ThetaExtension (R ⊗[k] R) U₀ L'}
    {T' K' : Type} [Group T'] [Group K'] {C'' : ThetaExtension (R ⊗[k] (R ⊗[k] R)) T' K'}
    {Y₀ : ThetaBaseChange C C' C''} [FiniteDimensional k R]

variable {Y : Type} [AddCommGroup Y] [Module k Y]
    {V : Inversion.Cover k} {v : OddPlace F}

variable [CharP k 2] [IsAlgClosed k]


open Hermitian.QuaternionModel.Hamilton Inversion.Integrality
variable {J₁ : Type} [Fintype J₁] [DecidableEq J₁]
    (ha : B.a = -1) (hb : B.b = -1) (b : Basis J₁ ℚ F)
local notation "hnorm" => hamilton_positive_norm ha hb σ
local notation "ρ" => isometryDiagonal sig hnorm dim

section
open scoped Classical
variable [Algebra (ZMod 2) k] [Algebra.IsAlgebraic (ZMod 2) k]
    {X₀ : Type} [AddCommGroup X₀] {T₁ : TateLevels F (Fin 3 ⊕ Fin m) k Z X₀}
    (w : HamiltonCurve.Omega k)
    (basis : OddPlace.IntegerBasis b)
    (q : TateQuotient ((PrimeTate.transport ha hb (HamiltonCurve.DivisionBasis.all_primes w) basis (HamiltonCurve.torsion_bound k)).power
      (Signature.diagonal sig m)) X₀)

local notation "c" => FiniteKernel.exponent k R
local notation "factors" => PlaneTate.factors (PrimeTate.transport ha hb (HamiltonCurve.DivisionBasis.all_primes w) basis (HamiltonCurve.torsion_bound k)) (Signature.diagonal sig m)
  (TateQuotient.integralRing q w) (TateQuotient.full q w) c

local notation "S₁" => orderLevel ha hb b (Signature.diagonal sig m)
  (TateQuotient.integralRing q w) (TateQuotient.full q w) c
local notation "sm₁" => small_orderLevel ha hb b (Signature.diagonal sig m)
  (TateQuotient.integralRing q w) (TateQuotient.full q w) c


variable {P₀ H₀ X₁ : Type} [AddCommGroup P₀] [AddCommGroup H₀] [AddCommGroup X₁]
    (A : DualMaps F (Fin 3 ⊕ Fin m) k X₀ X₁ H₀
      (Matrix ((Fin 3 ⊕ Fin m) × J₁) ((Fin 3 ⊕ Fin m) × J₁) Rational))
    (pic : Picard (q.integralRing w) P₀ A.matrix)
local instance finite_matrix_torsionFree : IsAddTorsionFree
    (Matrix ((Fin 3 ⊕ Fin m) × J₁) ((Fin 3 ⊕ Fin m) × J₁) Rational) :=
  .of_module_rat _

variable (curve : PrimeTate.CurvePullback (Signature.diagonal sig m) b ha hb
    (HamiltonCurve.DivisionBasis.all_primes w) basis (HamiltonCurve.torsion_bound k) A q)

local notation "s₀" => PrimeTate.Representative.integral (PrimeTate.CoordinateDuality.representative (PrimeTate.CurvePullback.coordinates curve))
local notation "C₀" => Picard.square pic (PrimeTate.Integral.f (s₀))
local notation "e₀" => (PrimeTate.Integral.e (s₀) + 2)
local notation "pol" => PrimeTate.Integral.polar (s₀) pic
local notation "φ" => Picard.hom pic (Picard.bundle pic (PrimeTate.Integral.f (s₀)))

theorem odd_place_exists (F : Type) [Field F] [NumberField F] : Nonempty (OddPlace F) := by
  obtain ⟨p,hp,lt,⟨τ⟩⟩ := Auxiliary.large_embedding F 2
  have odd := hp.out.odd_of_ne_two (ne_of_gt lt)
  exact ⟨⟨Auxiliary.EmbeddingPrime.place τ.toRingHom,
    Residues.odd_of_mem ⟨p,odd⟩ _ (Auxiliary.EmbeddingPrime.over τ.toRingHom)⟩⟩

set_option maxHeartbeats 6000000 in
theorem hamilton_restriction [IsTotallyReal F]
    (same : T₁.q = q.component)
    (L₀ : (C₀).Functorial T₁ E (q.points (factors).power same).ev)
    (comm : A.ThetaPairing T₁ φ)
    (ι : (R →ₐ[k] k) ↪ X₀) (kernel : ∀ x, A.ev φ (ι x) = 0)
    (rr : T₁.RiemannRoch ι) (test : Y₀.TangentTest)
    (J₀ : let tests := ((q.points (factors).power same).tests (q.coordinates T₁ same) (q.full w))
          SchemeSections ha hb b tests sm₁
            (SquareClass.evaluation ha hb b tests C₀ e₀ pol L₀) Y₀ J)
    {W₁ : Type} [AddCommGroup W₁] [Module k W₁]
    (sections : FourthPower k W₁ Y P₀ ((A.ev φ).comp
      (q.action w (q.projector ha hb b (factors).power i)).range.subtype))
    (Q : V.Square)
    {U W : Type} [AddCommGroup U] [Module k U] [AddCommGroup W] [Module k W]
    (E' : Evaluation k U W) (s : U →ₗ[k] U)
    (products :
      let points := q.points (factors).power same
      let tests := points.tests (q.coordinates T₁ same) (q.full w)
      let P := SquareClass.evaluation ha hb b tests C₀ e₀ pol L₀
      ∀ r : P.action.Δ, r.val = B.pointAt (sig.diagonal m) i →
        ∃ G : FactorRestriction (A := P.action) r Q E' s T₁ Y,
          ∀ j : OddIndex, j.n.Prime →
            Nonempty (PrimeRestriction G
              (q.action w (q.projector ha hb b (factors).power i)).range.subtype sections.evalM j)) :
    Conclusion S₁ i ρ k := by
  obtain ⟨u⟩ := odd_place_exists F
  refine HamiltonAt.all_places S₁ i ρ ?_ u
  intro v
  apply hamilton_cocycles (v := v) sig dim ha hb b w basis q A pic curve same L₀
    comm ι kernel rr test J₀ sections Q
  intro points tests P geo
  let op :=
    ((orderTate ha hb b tests sm₁ i (q.projection ha hb b (factors).power i) P
      (pair_orderLevel ha hb b (sig.diagonal m) (q.integralRing w) (q.full w) c
        ((s₀).weil pic same comm)) (points.geometry P geo)).action
      (form_dense (m := m) sig hnorm) J₀.basis).isogenies.operators
  have layers := (products op.pointAt rfl).choose_spec
  let layer := Classical.choice (layers v.index v.prime)
  let prod := layer.products (H := op) rfl
    (q.factorPoint ha hb b (factors).power i v)
    (q.factorPoint_zero ha hb b (factors).power i v) (by
      intro x
      rw [same]
      rfl)
  exact prod.cocycles

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits ProjectivePair.Cech in
set_option maxHeartbeats 6000000 in
theorem hamilton_atlas [IsTotallyReal F]
    (same : T₁.q = q.component)
    (L₀ : (C₀).Functorial T₁ E (q.points (factors).power same).ev)
    (comm : A.ThetaPairing T₁ φ)
    (ι : (R →ₐ[k] k) ↪ X₀) (kernel : ∀ x, A.ev φ (ι x) = 0)
    (rr : T₁.RiemannRoch ι) (test : Y₀.TangentTest)
    (J₀ : let tests := ((q.points (factors).power same).tests (q.coordinates T₁ same) (q.full w))
          SchemeSections ha hb b tests sm₁
            (SquareClass.evaluation ha hb b tests C₀ e₀ pol L₀) Y₀ J)
    {W₁ : Type} [AddCommGroup W₁] [Module k W₁]
    (sections : FourthPower k W₁ Y P₀ ((A.ev φ).comp
      (q.action w (q.projector ha hb b (factors).power i)).range.subtype))
    {X : Scheme.{0}} [IsAffineHom (pullback.diagonal (terminal.from X))]
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    {s : X ⟶ X} (inv : s ≫ s = 𝟙 X)
    (z₀ : Spec (CommRingCat.of k) ⟶ X)
    (pt : (Spec (CommRingCat.of k) ⟶ X) → X₀)
    (zero : ∀ x, x ≫ p = 𝟙 _ → pt x = 0 → origin z₀ ∈ Set.range x)
    (neg : ∀ x, x ≫ p = 𝟙 _ → pt (x ≫ s) = -pt x)
    (M : X.Modules) (over : s ≫ p = p)
    (η : M ⟶ (Scheme.Modules.pushforward s).obj M) (lin : Linearized η inv)
    (D₀ : ProjectivePair.Atlas X s (origin z₀)) (chart : SquareChart η D₀ over)
    (products :
      let points := q.points (factors).power same
      let tests := points.tests (q.coordinates T₁ same) (q.full w)
      let P := SquareClass.evaluation ha hb b tests C₀ e₀ pol L₀
      indexOne p M D₀ ∧ ∃ initial : InitialSections T₁ chart sections.evalM,
        ∀ j : OddIndex, j.n.Prime → ∀ r : P.action.Δ, r.val = B.pointAt (sig.diagonal m) i →
          Nonempty (PrimeSections (A := P.action) r
            (q.action w (q.projector ha hb b (factors).power i)).range.subtype initial j)) :
    Conclusion S₁ i ρ k := by
  obtain ⟨u⟩ := odd_place_exists F
  refine HamiltonAt.all_places S₁ i ρ ?_ u
  intro v
  have only := ProjectivePair.only_origin q.isogeny pt zero neg
  obtain ⟨van,initial,layers⟩ := products
  apply hamilton_cocycles (v := v) sig dim ha hb b w basis q A pic curve same L₀
    comm ι kernel rr test J₀ sections ((ProjectivePair.Cech.frame (chart.frame lin) van).square only)
  intro points tests P geo
  let op :=
    ((orderTate ha hb b tests sm₁ i (q.projection ha hb b (factors).power i) P
      (pair_orderLevel ha hb b (sig.diagonal m) (q.integralRing w) (q.full w) c
        ((s₀).weil pic same comm)) (points.geometry P geo)).action
      (form_dense (m := m) sig hnorm) J₀.basis).isogenies.operators
  let layer := Classical.choice (layers v.index v.prime op.pointAt rfl)
  have prod := layer.sheaf_products (H := op) rfl
    (q.factorPoint ha hb b (factors).power i v)
    (q.factorPoint_zero ha hb b (factors).power i v) (by
      intro x
      rw [same]
      rfl)
  exact (Classical.choice prod).cocycles lin van only

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits ProjectivePair.Cech in
set_option maxHeartbeats 6000000 in
theorem hamilton_external [IsTotallyReal F]
    (same : T₁.q = q.component)
    (L₀ : (C₀).Functorial T₁ E (q.points (factors).power same).ev)
    (comm : A.ThetaPairing T₁ φ)
    (ι : (R →ₐ[k] k) ↪ X₀) (kernel : ∀ x, A.ev φ (ι x) = 0)
    (rr : T₁.RiemannRoch ι) (test : Y₀.TangentTest)
    (J₀ : let tests := ((q.points (factors).power same).tests (q.coordinates T₁ same) (q.full w))
          SchemeSections ha hb b tests sm₁
            (SquareClass.evaluation ha hb b tests C₀ e₀ pol L₀) Y₀ J)
    {W₁ : Type} [AddCommGroup W₁] [Module k W₁]
    (sections : FourthPower k W₁ Y P₀ ((A.ev φ).comp
      (q.action w (q.projector ha hb b (factors).power i)).range.subtype))
    {X : Scheme.{0}} [IsAffineHom (pullback.diagonal (terminal.from X))]
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    {s : X ⟶ X} (inv : s ≫ s = 𝟙 X)
    (z₀ : Spec (CommRingCat.of k) ⟶ X)
    (pt : (Spec (CommRingCat.of k) ⟶ X) → X₀)
    (zero : ∀ x, x ≫ p = 𝟙 _ → pt x = 0 → origin z₀ ∈ Set.range x)
    (neg : ∀ x, x ≫ p = 𝟙 _ → pt (x ≫ s) = -pt x)
    (M : X.Modules) (over : s ≫ p = p)
    (η : M ⟶ (Scheme.Modules.pushforward s).obj M) (lin : Linearized η inv)
    (D₀ : ProjectivePair.Atlas X s (origin z₀)) (chart : SquareChart η D₀ over)
    {J₂ : Type} [Fintype J₂] (basisY : Basis J₂ k Y)
    (cross : (Y ⊗[k] firstCohomology p D₀ M) ≃ₗ[k] (T₁.level 1).space)
    (van : indexOne p M D₀)
    (products :
      let points := q.points (factors).power same
      let tests := points.tests (q.coordinates T₁ same) (q.full w)
      let P := SquareClass.evaluation ha hb b tests C₀ e₀ pol L₀
      let initial := externalSections T₁ chart sections.evalM basisY cross
        ∀ j : OddIndex, j.n.Prime → ∀ r : P.action.Δ, r.val = B.pointAt (sig.diagonal m) i →
          Nonempty (PrimeSections (A := P.action) r
            (q.action w (q.projector ha hb b (factors).power i)).range.subtype initial j)) :
    Conclusion S₁ i ρ k := by
  exact hamilton_atlas sig dim ha hb b w basis q A pic curve same L₀ comm ι kernel rr test
    J₀ sections p inv z₀ pt zero neg M over η lin D₀ chart
    ⟨van,externalSections T₁ chart sections.evalM basisY cross,products⟩

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits ProjectivePair.Cech in
set_option maxHeartbeats 6000000 in
theorem hamilton_prime_levels [IsTotallyReal F]
    (same : T₁.q = q.component)
    (L₀ : (C₀).Functorial T₁ E (q.points (factors).power same).ev)
    (comm : A.ThetaPairing T₁ φ)
    (ι : (R →ₐ[k] k) ↪ X₀) (kernel : ∀ x, A.ev φ (ι x) = 0)
    (rr : T₁.RiemannRoch ι) (test : Y₀.TangentTest)
    (J₀ : let tests := ((q.points (factors).power same).tests (q.coordinates T₁ same) (q.full w))
          SchemeSections ha hb b tests sm₁
            (SquareClass.evaluation ha hb b tests C₀ e₀ pol L₀) Y₀ J)
    {W₁ : Type} [AddCommGroup W₁] [Module k W₁]
    (sections : FourthPower k W₁ Y P₀ ((A.ev φ).comp
      (q.action w (q.projector ha hb b (factors).power i)).range.subtype))
    {X : Scheme.{0}} [CompactSpace X]
    {Λ A₀ : Type} [CommRing A₀] [SetLike Λ A₀] [AddSubgroupClass Λ A₀]
    {𝒜 : ℕ → Λ} [GradedRing 𝒜] (j : X ⟶ Proj 𝒜) [IsClosedImmersion j]
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    {s : X ⟶ X} (inv : s ≫ s = 𝟙 X)
    (z₀ : Spec (CommRingCat.of k) ⟶ X) (rat : z₀ ≫ p = 𝟙 _) (fix : z₀ ≫ s = z₀)
    {U : X.Opens} (inside : origin z₀ ∈ U)
    (pt : (Spec (CommRingCat.of k) ⟶ X) → X₀)
    (zero : ∀ x, x ≫ p = 𝟙 _ → pt x = 0 → origin z₀ ∈ Set.range x)
    (neg : ∀ x, x ≫ p = 𝟙 _ → pt (x ≫ s) = -pt x)
    (L M : X.Modules) (over : s ≫ p = p)
    (η : M ⟶ (Scheme.Modules.pushforward s).obj M) (lin : Linearized η inv)
    (α : L ⟶ (Scheme.Modules.pushforward s).obj L) (root : Linearized α inv)
    (loc : LocalSquare α η U)
    (products :
      let points := q.points (factors).power same
      let tests := points.tests (q.coordinates T₁ same) (q.full w)
      let P := SquareClass.evaluation ha hb b tests C₀ e₀ pol L₀
      ∀ (D₀ : ProjectivePair.Atlas X s (origin z₀)) (eq : D₀.U (origin z₀) = U),
      let chart := (fixed_chart z₀ rat fix over root loc D₀ eq).choose
      indexOne p M D₀ ∧ ∃ initial : InitialSections T₁ chart sections.evalM,
        ∀ j : OddIndex, j.n.Prime → ∀ r : P.action.Δ, r.val = B.pointAt (sig.diagonal m) i →
          Nonempty (PrimeSections (A := P.action) r
            (q.action w (q.projector ha hb b (factors).power i)).range.subtype initial j)) :
    Conclusion S₁ i ρ k := by
  have := separated j
  obtain ⟨D₀,eq⟩ := prescribed z₀ j inv rat fix loc inside
  exact hamilton_atlas sig dim ha hb b w basis q A pic curve same L₀ comm ι kernel rr test
    J₀ sections p inv z₀ pt zero neg M over η lin D₀
    (fixed_chart z₀ rat fix over root loc D₀ eq).choose (products D₀ eq)

end
end HamiltonSplit
end
end ACSP.Arithmetic
