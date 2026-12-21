import ACSP.AlbertTameIntegral
import ACSP.AlbertTorusAction

/-! # The two split tori for centrality in the exceptional case of Theorem B -/
namespace ACSP.Arithmetic
open Module Topology Hermitian NumberField IsDedekindDomain Cayley Cayley.Double
open scoped Matrix Matrix.Norms.Elementwise NumberField.AdeleRing LocalAlbert
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
  LocalAlbert.group
open Detection Kernel Hermitian.QuaternionModel AmbientPlane.LocalActions
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
variable {F V : Type} [Field F] [NumberField F] [IsTotallyReal F]
    [NonAssocRing V] [Module F V] [StarRing V]
    [IsScalarTower F V V] [SMulCommClass F V V] [Nontrivial V] [FiniteDimensional F V]
    (M : Composition F V) (d : Fˣ)
    (ξ : F →+* ℝ) (pos : ∀ ν : F →+* ℝ, ∀ x : V, x ≠ 0 → 0 < ν (M.norm x))

local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "S" => albert_scalar M
local notation "Γ" => automorphisms (weights d) S
local notation "T" => Composition.Tensor.completed M
local notation "b" => Module.finBasis F (space (weights d) S)
local notation "reg" => Composition.trace_regular (Fiber.anisotropic ξ pos)
local notation "ρ" => Fiber.diagonal T reg b
local notation "H" => LocalGroups.H (Fiber.groups T reg b)



open scoped Quaternion
attribute [local instance] Composition.Subplane.ring
attribute [local instance] Regular.normed Regular.algebra Regular.complete Regular.conjugation

open ScalarConjugation

def AlbertPositiveRank {K O : Type} [Field K] [NonAssocRing O] [Module K O] [StarRing O]
    [IsScalarTower K O O] [SMulCommClass K O O] (N : Composition K O) (c : Kˣ) : Prop :=
  ∃ L : SplitLine c.val, Function.Injective (L.torus N.scalar)

omit [NumberField F] [IsTotallyReal F] in
theorem real_dense_albert : DenseRange ξ := by
  apply (Rat.denseRange_cast (𝕜 := ℝ)).mono
  rintro _ ⟨q,rfl⟩
  exact ⟨(q : F),map_ratCast ξ q⟩

open Composition.Tensor
attribute [local instance] Composition.Tensor.entries Composition.Tensor.normed
  Composition.Tensor.multiplication

def AlbertRealRank : Prop :=
  letI := ξ.toAlgebra
  letI := conjugation M ℝ (real_dense_albert ξ)
  AlbertPositiveRank (Composition.Tensor.algebra M ℝ (real_dense_albert ξ))
    (Units.map ξ.toMonoidHom d)

/-- The external centrality assertion is only needed for an S with
positive split rank both at the distinguished real place and at z. -/
def AlbertRankCentrality (z : Pl) : Prop :=
  AlbertRealRank M d ξ →
  AlbertPositiveRank (T z).N (Fiber.weight d z) →
    CentralAway ρ z

omit [IsTotallyReal F] in
theorem real_albert_line (neg : ξ d.val < 0) : AlbertRealRank M d ξ := by
  let _ := ξ.toAlgebra
  let _ := conjugation M ℝ (real_dense_albert ξ)
  let L : SplitLine (Units.map ξ.toMonoidHom d).val :=
    splitLine neg.ne (Real.sq_sqrt (neg_nonneg.mpr neg.le))
  exact ⟨L,L.composition_injective (Composition.Tensor.algebra M ℝ (real_dense_albert ξ))⟩

omit [IsTotallyReal F] in
theorem finite_albert_line (z : Pl) {r : z.adicCompletion F}
    (square : r^2 = -algebraMap F (z.adicCompletion F) d.val) :
    AlbertPositiveRank (T z).N (Fiber.weight d z) := by
  let L : SplitLine (Fiber.weight d z).val := splitLine (Fiber.weight d z).ne_zero square
  exact ⟨L,L.composition_injective (T z).N⟩

set_option maxHeartbeats 550000 in
theorem albert_rank_integral
    (dim : finrank F V = 8)
    (neg : ξ d.val < 0) (other : ∀ ν : F →+* ℝ, ν ≠ ξ → 0 < ν d.val) :
    ∃ w z : Pl, w ≠ z ∧ ∃ odd : (2 : 𝓞 F) ∉ w.asIdeal,
      (∃ r : z.adicCompletion F, r^2 = -algebraMap F (z.adicCompletion F) d.val) ∧
      (AlbertRankCentrality M d ξ pos z →
      (∀ A : Composition.Subplane M (algebraMap F (w.adicCompletion F)),
        AlbertTamePlane d ξ (A.odd_at odd)
          ((QuadraticForms.reduced_norm F).model (A.definite (Fiber.positive_norm pos)) ξ)) →
      Fiber.integerConclusion T reg b (Finite (MeasurableMeta ρ))
        (Nat.card (MeasurableMeta ρ) = 2)) := by
  obtain ⟨w,z,ne,odd,⟨r,square⟩,h⟩ := albert_tame_integral M d ξ pos dim neg other
  refine ⟨w,z,ne,odd,⟨r,square⟩,?_⟩
  intro central
  exact h (central (real_albert_line M d ξ neg) (finite_albert_line M d z square))

end
end ACSP.Arithmetic
