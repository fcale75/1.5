import ACSP.HamiltonCoherentIndex
import ACSP.HamiltonCongruenceSubgroup
import ACSP.QuaternionLatticeKernel
import ACSP.PrescribedNegativeValue

/-! # The Hamilton case with a prescribed negative coefficient

Use real diagonalizations to choose the rational vector. The input about
the elliptic power still depends on the coefficient and the place, but
the conclusion on the kernel applies to the original space in any basis. -/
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

variable {P₀ H₀ X₁ : Type} [AddCommGroup P₀] [AddCommGroup H₀] [AddCommGroup X₁]
    (A : DualMaps F (Fin 3 ⊕ Fin m) k X₀ X₁ H₀
      (Matrix ((Fin 3 ⊕ Fin m) × J₁) ((Fin 3 ⊕ Fin m) × J₁) Rational))
    (pic : Picard (q.integralRing w) P₀ A.matrix)
attribute [local instance] finite_matrix_torsionFree

variable (curve : PrimeTate.CurvePullback (Signature.diagonal sig m) b ha hb
    (HamiltonCurve.DivisionBasis.all_primes w) basis (HamiltonCurve.torsion_bound k) A q)

local notation "s₀" => PrimeTate.Representative.integral (PrimeTate.CoordinateDuality.representative (PrimeTate.CurvePullback.coordinates curve))
local notation "C₀" => Picard.square pic (PrimeTate.Integral.f (s₀))
local notation "e₀" => (PrimeTate.Integral.e (s₀) + 2)
local notation "pol" => PrimeTate.Integral.polar (s₀) pic
local notation "φ" => Picard.hom pic (Picard.bundle pic (PrimeTate.Integral.f (s₀)))

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits ProjectivePair ProjectivePair.Cech
open ProjectivePair.Cech.OddCohomology
open scoped CategoryTheory.MonObj
attribute [local instance] QuotientGeometry.zg QuotientGeometry.zc QuotientGeometry.zp QuotientGeometry.jm QuotientGeometry.rm
attribute [local instance] QuotientGeometry.FullPower.ringR QuotientGeometry.FullPower.groupPic
set_option maxHeartbeats 24000000
set_option Elab.async false

variable [IsTotallyReal F]


open IntegralRows RealIsometries QuadraticForms

def InEveryLattice {I : Type} [Fintype I] [DecidableEq I] {d : I → Fˣ}
    (S : Choices B d) (t : I) (u : H.group →* (FiniteIsometries.groups B d).H)
    (K : Type) [Field K] [CharP K 2] : Prop :=
  ∀ {T : Type} [Fintype T] [DecidableEq T] (c : W₀ ≃+ (T → ℚ)) (n : ℕ+),
    ∃ U : OpenSubgroup (FiniteIsometries.groups B d).H,
      AllPlacesAt S t u K U ∧
      lattice u U ≤ (Principal.subgroup (latticeRepresentation H c) n).toSubgroup.map
        (latticeStabilizer H c).subtype ∧
      ∃ r : ℕ+, (Principal.subgroup (latticeRepresentation H c) r).toSubgroup.map
        (latticeStabilizer H c).subtype ≤ lattice u U

omit [IsAlgClosed k] [Algebra (ZMod 2) k] [Algebra.IsAlgebraic (ZMod 2) k] [IsTotallyReal F] in
set_option maxHeartbeats 3000000 in
theorem Conclusion.action {S : Choices B (sig.diagonal m)}
    (h : Conclusion S i ρ k) :
    IdealConclusion S i ρ k ∧ InEveryLattice S i ρ k ∧ Principal.ActionInfinite (definingAction H) := by
  have std := signature_model sig hnorm dim
  refine ⟨h.ideal,?_,std.infinite (h.integral_models (sig.coordinates hnorm dim).symm)⟩
  intro T _ _ c n
  have lat := basisModel_defining H c
  exact h.congruence_subgroup (sig.coordinates hnorm dim).symm (basisModel H c)
    (std.compare lat) (lat.compare std) n

def coherentActionCase : Prop :=
  ∀
    {X : Over (Spec (CommRingCat.of k))} [GrpObj X] [IsProper X.hom]
    [AlgebraicGeometry.IsIntegral X.left]
    {Λ A₀ : Type} [CommRing A₀] [SetLike Λ A₀] [AddSubgroupClass Λ A₀]
    {𝒜 : ℕ → Λ} [GradedRing 𝒜] (j : X.left ⟶ Proj 𝒜) [IsClosedImmersion j]
    (L M : X.left.Modules)
    (T₂ : TensorSquare L M)
    (α : L ⟶ (Scheme.Modules.pushforward (inverseMap X)).obj L) [IsIso α]
    (source : LineQuotient (sig := sig) (ha := ha) (hb := hb) i (PlaneTate.factors (PrimeTate.transport ha hb (HamiltonCurve.DivisionBasis.all_primes w) basis
      (HamiltonCurve.torsion_bound k)) (Signature.diagonal sig m) (q.integralRing w) (q.full w) 0).power s₀ pic X M),
    let geo := source.geometry
    ∀ [AlgebraicGeometry.IsIntegral geo.Z.left]
    (f : q.integralRing w → (geo.Z ⟶ geo.Z))
    (real : ∀ u, OddCohomology.realizes geo.V₀ (q.action w) u (f u))
    (values : PicardValues (X := geo.Z) (geo.downstairs (pic.bundle (s₀).f)) P₀)
    (agree : ∀ u, values.value (f u) = (C₀).pull u ((C₀).L + (C₀).L))
    (embed : X₁ →+ P₀) (_inj : Function.Injective embed)
    (reps : PicardRepresentatives geo.V₀ geo.downstairs pic.inv
      (fun a => embed.comp (A.ev (pic.hom a))))
    (pullData : ∀ t : geo.Z ⟶ geo.Z, Nonempty ((Scheme.Modules.pullback t.left).obj
      (geo.downstairs (pic.bundle (s₀).f)) ≅ geo.downstairs (values.value t)))
    (selected : QuotientGeometry.SelectedCohomology geo)
    (full : QuotientGeometry.FullCohomology geo),
    let _ := selected.pp
    let _ := selected.pi
    let firstData := selected.toGeometry geo
    let powerData := full.toPower geo
    ∀
    {Zdual : Over (Spec (CommRingCat.of k))} [GrpObj Zdual] [IsProper Zdual.hom]
    (labelDual : Multiplicative X₁ ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Zdual))
    (degrees : QuotientGeometry.DualDegrees geo powerData labelDual)
    (cover : Atlas geo.Z.left (inverseMap geo.Z)
      (OddCohomology.identityPoint geo.Z (IsLocalRing.closedPoint k))),
    let levels := OddCohomology.allAcyclic (Z := X) T₂.free_square
    let aff := OddCohomology.allAcyclic (Z := geo.Z) (reps.line (pic.bundle (s₀).f))
    let fullData := geo.cech_of_index f real values agree reps pullData T₂ levels firstData cover aff
    let coord := degrees.coordinates firstData (reps.line _)
    let n := FiniteKernel.exponent k coord.R
    let lev := orderLevel ha hb b (Signature.diagonal sig m) (q.integralRing w) (q.full w) n
    let _ : IsMonHom (degrees.associated (pic.bundle (s₀).f)) := degrees.hom _
    let _ : IsLocalRing coord.R := degrees.origin_local firstData (reps.line _)
    ∀ (_factors : QuotientGeometry.CurveFactors geo powerData)
      (h : fullData.picardKernel coord)
      (_separates : fullData.detectsFirstOrder coord h),
    IdealConclusion lev i ρ k ∧ InEveryLattice lev i ρ k ∧ Principal.ActionInfinite (definingAction H)

theorem coherentActionCase_of_index
    (proof : coherentIndexCase (i := i) sig dim ha hb b w basis q A pic curve) :
    coherentActionCase (i := i) sig dim ha hb b w basis q A pic curve := by
  intro X _ _ _ Λ A₀ _ _ _ 𝒜 _ j _ L M T₂ α _ source geo _ f real values agree embed inj
    reps pullData selected full proper integral firstData powerData Zdual _ _ labelDual degrees
    cover levels aff fullData coord n lev hom localRing ell h sep
  exact Conclusion.action sig dim ha hb (proof (X := X) (𝒜 := 𝒜) (Zdual := Zdual)
    j L M T₂ α source f real values agree embed inj reps pullData selected full labelDual
    degrees cover ell h sep)

theorem hamilton_real_signature {u : Fˣ}
    {r : W₀ ≃ₗ[D] ((Fin 3 ⊕ Fin m) → D)}
    (real : RealSignature B r H σ) (sign : singleNegative σ u) :
    ∃ (v : W₀) (s : Signature H σ v u.val) (rank : 3 + m = finrank D W₀),
      ∀ (z : TateQuotient ((PrimeTate.transport ha hb (HamiltonCurve.DivisionBasis.all_primes w)
          basis (HamiltonCurve.torsion_bound k)).power (s.diagonal m)) X₀)
        (classes : Picard (z.integralRing w) P₀ (TateQuotient.dualMaps z w).matrix),
      coherentActionCase (i := i) s rank ha hb b w basis z (TateQuotient.dualMaps z w) classes
        (PrimeTate.pointDuality (s.diagonal m) b ha hb (HamiltonCurve.DivisionBasis.all_primes w)
          basis (HamiltonCurve.torsion_bound k) z) := by
  have hd : B.definite := fun τ => by rw [ha,hb,map_neg,map_one]; constructor <;> norm_num
  obtain ⟨v,s⟩ := real.prescribed hd (hamilton_positive_norm ha hb σ) sign
  have rank : 3 + m = finrank D W₀ := by rw [r.finrank_eq,finrank_pi_fintype]; simp
  refine ⟨v,s,rank,?_⟩
  intro z classes
  exact coherentActionCase_of_index (i := i) s rank ha hb b w basis z _ classes _
    (hamilton_coherent_index (i := i) s rank ha hb b w basis z classes)

end
end HamiltonSplit
end
end ACSP.Arithmetic
