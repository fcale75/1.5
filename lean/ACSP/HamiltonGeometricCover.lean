import ACSP.HamiltonThetaCover

/-! # The odd quotient of the power of the cubic has first-order detection -/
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


variable {k : Type} [Field k] {i : Fin 3 ⊕ Fin m}

variable [CharP k 2] [IsAlgClosed k]


open Hermitian.QuaternionModel.Hamilton Inversion.Integrality
variable {J₁ : Type} [Fintype J₁] [DecidableEq J₁]
    (ha : B.a = -1) (hb : B.b = -1) (b : Basis J₁ ℚ F)
local notation "hnorm" => hamilton_positive_norm ha hb σ
local notation "ρ" => isometryDiagonal sig hnorm dim

section
open scoped Classical
variable [Algebra (ZMod 2) k] [Algebra.IsAlgebraic (ZMod 2) k]
    {X₀ : Type} [AddCommGroup X₀]
    (w : HamiltonCurve.Omega k)
    (basis : OddPlace.IntegerBasis b)
    (q : TateQuotient ((PrimeTate.transport ha hb (HamiltonCurve.DivisionBasis.all_primes w) basis (HamiltonCurve.torsion_bound k)).power
      (Signature.diagonal sig m)) X₀)

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits ProjectivePair ProjectivePair.Cech
open ProjectivePair.Cech.OddCohomology
open scoped CategoryTheory.MonObj
attribute [local instance] finite_matrix_torsionFree
variable [IsTotallyReal F] {P₀ : Type} [AddCommGroup P₀]
    {Z : Over (Spec (CommRingCat.of k))} [GrpObj Z] [IsProper Z.hom]
    [AlgebraicGeometry.IsIntegral Z.left]
    {system : PicardSystem Z.left P₀}
    {products : PicardProducts Z}
set_option maxHeartbeats 7500000


open HamiltonCurve LocalFrameMap PicardSystem
variable {E : Over (Spec (CommRingCat.of k))} [GrpObj E]
    [IsProper E.hom] [AlgebraicGeometry.IsIntegral E.left]
    {C : Type} [AddCommGroup C]
    {u : Multiplicative (Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ E)}
    (R : PicardSystem E.left C)

open TateQuotient.CurveMap
variable {Y : Over (Spec (CommRingCat.of k))} [GrpObj Y] [IsProper Y.hom]
    [AlgebraicGeometry.IsIntegral Y.left]


open Index IntegralRows
local notation "tp" => PrimeTate.transport ha hb (HamiltonCurve.DivisionBasis.all_primes w)
  basis (HamiltonCurve.torsion_bound k)
local notation "powerData₀" => PlaneTate.power tp (Signature.diagonal sig m)
local notation "h₀" => TateFactors.power (PlaneTate.factors (tp) (Signature.diagonal sig m)
  (q.integralRing w) (q.full w) 0)
local notation "proj₀" => TateQuotient.action q w (TateQuotient.projector q ha hb b (h₀) i)


variable {Y₀ : Over (Spec (CommRingCat.of k))} [GrpObj Y₀] [IsProper Y₀.hom]
    [AlgebraicGeometry.IsReduced Y₀.left]

attribute [local instance] TateQuotient.FactorMaps.group TateQuotient.FactorMaps.proper
  TateQuotient.FactorMaps.integral TateQuotient.FactorMaps.jm TateQuotient.FactorMaps.rm
  ComplementIndex.ringR ComplementIndex.groupPic

theorem hamilton_geometric_cover
    (T : PicardProducts E)
    (j : Spec (CommRingCat.of (Pole.R k)) ⟶ E.left) [IsOpenImmersion j]
    (over : j ≫ E.hom = Spec.map (CommRingCat.ofHom (Pole.scalar k)))
    (pts : ∀ x y h, Spec.map (CommRingCat.ofHom (Pole.value h)) ≫ j =
      (u (.ofAdd (.some x y h))).left)
    (p : ((Fin 3 ⊕ Fin m) × J₁) → (Y ⟶ E)) [∀ i, IsMonHom (p i)]
    (product : IsLimit (Fan.mk (f := fun _ : ((Fin 3 ⊕ Fin m) × J₁) => E) Y p))
    (y : J₁ × Complement i → (Y₀ ⟶ E)) [∀ l, IsMonHom (y l)]
    (part : IsLimit (Fan.mk (f := fun _ : J₁ × Complement i => E) Y₀ y))
    (π₀ : Y ⟶ Z) [IsMonHom π₀]
    (onto : Function.Surjective (onPoints π₀))
    (ker : pointKernel π₀ (labels u p product) = q.φ.ker)
    (quot : translationQuotient π₀ (labels u p product) q.φ.ker)
    (positive : i ≠ .inl 0)
    (eZ : ACSP.Inversion.ProjectivePair.AffinePairs Z.left)
    {Y₁ : Over (Spec (CommRingCat.of k))} [GrpObj Y₁] [IsProper Y₁.hom]
    [AlgebraicGeometry.IsIntegral Y₁.left]
    (l : J₁ → (Y₁ ⟶ E)) [∀ j, IsMonHom (l j)]
    (sel : IsLimit (Fan.mk (f := fun _ : J₁ => E) Y₁ l))
    (picard : picardVarieties k) (dualExists : Polarization.HasDual k) [AlgebraicGeometry.Flat π₀.left]
    (ell : ∀ O : OriginClass u R, TateQuotient.curveCharts u R.rep O.base →
      closedDual u (TateQuotient.originEmbedding O T) T R.rep)
    (other : ∀ O : OriginClass u R, TateQuotient.curveCharts u R.rep O.base →
      ∃ D₀ : ComplementIndex (I := J₁) i Y₀, ∀ b, TateQuotient.polarMatrix O D₀.system w
        (axis y part) b (D₀.ρ (D₀.data.polar b)))
    (selected : ∀ O : OriginClass u R, TateQuotient.curveCharts u R.rep O.base →
      ∀ {B : Over (Spec (CommRingCat.of k))} [GrpObj B] [IsProper B.hom]
      [AlgebraicGeometry.IsIntegral B.left] (r : Z ⟶ B) [IsMonHom r] (s : B ⟶ Z) [IsMonHom s],
      s ≫ r = 𝟙 B → Nonempty (EllipticIndex O w (axis l sel) (equalizer r (1 : Z ⟶ B))))
    (full : ∀ O : OriginClass u R, TateQuotient.curveCharts u R.rep O.base →
      ∃ V : EllipticIndex O w (fun j : J₁ × (Fin 3 ⊕ Fin m) => axis p product j.swap) Z,
        HasDualDegrees p product (Equiv.prodComm _ _) V system products) :
    ∃ n : ℕ,
    let lev := orderLevel ha hb b (Signature.diagonal sig m) (q.integralRing w) (q.full w) n
    IdealConclusion lev i ρ k ∧ InEveryLattice lev i ρ k ∧ Principal.ActionInfinite (definingAction H) := by
  obtain ⟨v,back,hv,coord,O,⟨charts⟩,embed,inj,eq,D,f,law,⟨maps⟩,h⟩ :=
    hamilton_curve_degrees (i := i) sig dim ha hb b w basis q (system := system)
      (products := products) R T j over pts p product y part π₀ onto ker quot
  have : Nonempty J₁ := by
    cases isEmpty_or_nonempty J₁ with
    | inl h =>
      have one := b.sum_repr (1 : F)
      rw [Fintype.sum_empty] at one
      exact (zero_ne_one one).elim
    | inr h => exact h
  let α := fun t => axis p product t ≫ π₀
  have inc (t) (x : Points k) : u (.ofAdd x) ≫ α t = v (.ofAdd (q.φ (Pi.single t x))) := by
    unfold α
    rw [← Category.assoc,on_axis,hv]
  have image := q.dual_range v system O back T coord products α inc embed eq charts
  obtain ⟨D₀,entries⟩ := other O charts
  obtain ⟨V₂⟩ := selected O charts maps.r maps.j maps.split
  obtain ⟨V₁,dual⟩ := full O charts
  obtain ⟨Zdual,grp,pr,red,B₁,B₂,a₁,a₂,Q,N,label,cl,⟨laws⟩⟩ := dual.identify embed inj image
  obtain ⟨reps,polar,act⟩ := h (ell O charts)
  have hquot : translationQuotient π₀ (labels u p product) (powerData₀).subgroup :=
    q.ker ▸ quot
  have cover := Polarization.cubic_cover O T picard (TateQuotient.affineModel u j over pts)
    charts p product π₀ onto hquot q.isogeny.degree q.isogeny.odd
    (fun _ h => (powerData₀).bounds.choose_spec.killed h)
  exact degreeActionCase.of_cover (i := i) sig dim ha hb b w basis q _ _ _ system v embed products
    f law reps polar act dualExists cover eZ p product y part π₀ hv quot positive maps D₀ entries
    l sel V₂ V₁ label Q N cl laws

end
end HamiltonSplit
end
end ACSP.Arithmetic

