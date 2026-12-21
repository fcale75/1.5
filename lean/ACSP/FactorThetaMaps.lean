import ACSP.FactorThetaMatrix
import ACSP.ThetaBundleConjugation

/-! # The level-one matrix and its commutator test up to scalar -/
namespace ACSP.Arithmetic.HamiltonSplit
open Hermitian Hermitian.QuaternionModel Hermitian.QuaternionModel.Hamilton Module Topology
open NumberField IsDedekindDomain Filter Inversion.Integrality
open scoped Quaternion Matrix
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper

variable {F D I J : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {B : QuaternionModel F D} {d : I → Fˣ}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "L" => FiniteIsometries.groups B d
local notation "δ" => FiniteIsometries.diagonal B d
local notation "Mat" => Matrix (I × J) (I × J) Rational
variable (ha : B.a = -1) (hb : B.b = -1) (b : Basis J ℚ F)
local notation "α" => Hamilton.action b ha hb d
open Inversion TensorProduct
variable {O : Subring (Matrix (I × J) (I × J) Rational)} {S : Choices B d} {c : ℕ}
    {k N Z X : Type} [Field k] [AddCommGroup N] [Module k N] [AddCommGroup Z] [Module k Z]
    [AddCommGroup X] {E : Evaluation k N Z} {T : TateLevels F I k Z X}
local notation "Δ" => domain O α
open AlgebraicGeometry CategoryTheory MonObj ProjectivePair.Cech.OddCohomology

variable {P Q : Over (Spec (CommRingCat.of k))} [GrpObj P] [GrpObj Q] [IsCommMonObj P]
    {φ : P ⟶ Q} [IsMonHom φ] (coord : KernelCoordinates φ) [IsLocalRing coord.R]
    (H : ThetaScheme φ) (f : O → (P ⟶ P))
local notation "c₀" => FiniteKernel.exponent k coord.R


variable (A : OddTateTests S (Hamilton.action b ha hb d) O) (h : SmallLevel S (Hamilton.action b ha hb d) O (FiniteKernel.exponent k coord.R))
    (V : T.EvaluationPulls S E (domain O (Hamilton.action b ha hb d)))

variable [CharP k 2] {C : ProjectivePair.Cech.FirstSpace k}
    {j : (T.level 1).space ≃ₗ[k] C.H1}

set_option maxHeartbeats 1200000 in
theorem FactorThetaMatrix.of_maps
    (pos : 0 < finrank k (T.level 1).space)
    (W : ThetaScheme.BundleRealization coord H j)
    (center : H.scalarCentreAt (DualNumber k))
    (lifts : ∀ (g : Δ) (hg : (δ) g.val ∈ S.box.level),
      ∃ l : H.LiftOver (f (A.units h ⟨g.val,hg⟩).val),
      ∃ a : ProjectivePair.Cech.FirstSpace.Map C C, W.conjugatesMap l a ∧
        ∃ c : k, ∀ z : (T.level 1).space, V.action.classes g z.val =
          (j.symm (c • a.pull (j z))).val) :
    ∃ n : ℕ, Nonempty (Fin n) ∧
      ∃ matrix : FactorThetaMatrix ha hb b coord H f A h V (Fin n),
        ThetaScheme.MatrixTest coord matrix.M := by
  have : FiniteDimensional k (T.level 1).space := Module.finite_of_finrank_pos pos
  let n := finrank k (T.level 1).space
  have ne : Nonempty (Fin n) := ⟨⟨0,pos⟩⟩
  let basis : Basis (Fin n) k (T.level 1).space := Module.finBasis k _
  choose l cov using lifts
  let mat : FactorThetaMatrix ha hb b coord H f A h V (Fin n) :=
    { basis := basis
      M := W.matrix basis
      unit := W.unit basis
      law := W.law basis
      lift := l
      cov := by
        intro g hg stable
        obtain ⟨a,hmap,c,hc⟩ := cov g hg
        apply W.intertwines_of_map (l g hg) a basis hmap _ c
        intro x
        have eq : (V.action.classes g).toLinearMap.restrict stable x =
            j.symm (c • a.pull (j x)) := Subtype.ext (hc x)
        rw [eq,j.apply_symm_apply] }
  exact ⟨n,ne,mat,W.test basis center⟩

end
end ACSP.Arithmetic.HamiltonSplit
