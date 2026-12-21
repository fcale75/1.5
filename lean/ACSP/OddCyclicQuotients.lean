import ACSP.OddThetaQuotients
import ACSP.CyclicIsogeny
import ACSP.CyclicDiscriminant

/-! # The odd ramification quotient from a degree p isogeny -/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel
attribute [local instance] Regular.normed Regular.algebra Regular.complete Regular.conjugation
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
noncomputable section

variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D]
    {B : QuaternionModel F D} [IsTotallyReal F]

open Module

variable {W : Type} [AddCommGroup W] [Module D W] [FiniteDimensional D W]
    {H : Form D W} {σ : F →+* ℝ} {e : W} {a : F} {m : ℕ}
    [CharZero D]
    (sig : Signature H σ e a) (dim : 3 + m = finrank D W)

local notation "N" => FiniteIsometries.groups B (sig.diagonal m)
local notation "T" => FiniteIsometries.factors B (sig.diagonal m)
local notation "S" => FiniteIsometries.factors B (sig.diagonal m ∘ Sum.inl)
local notation "u" => FiniteIsometries.standard B (sig.diagonal m)
local notation "s" => FiniteIsometries.standard B (sig.diagonal m ∘ Sum.inl)


local instance : Fact (∀ r : F, r ^ 2 ≠ B.a + 0*r) := B.field_condition

variable (hd : B.definite)
local notation "norms" => QuadraticForms.reduced_norm F
local notation "Z₁" => FiniteQuaternions.algebras B (PositiveNorms.model norms hd σ)
  (FiniteQuaternions.ordinary B)

open FiniteIsometries


set_option maxHeartbeats 2600000 in
theorem odd_cyclic_quotients
    (r : RamifiedPrime B)
    (higher : ∀ᶠ v in cofinite, (∃ t : ℕ, Balls.DegreeOneAt v t) →
      TrivialAbAway ((T).diagonal u) v)
    (division : FiniteOrbitsAway ((S).diagonal s) r.v)
    (split : UnboundedPlaces B (FiniteOrbitsAway ((S).diagonal s)))
    (surface : Picard.FixedShimura B.a σ (Units.mk0 a sig.nonzero))
    (ι : PadicAlgCl 2 ≃+* ℂ)
    (forms : LocalGroups.TensorCompatibility (Z₁).points ι
      (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units)
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H))
    {ℓ : ℕ} [Fact ℓ.Prime] [Fact (2 < ℓ)] {k : Type} [Field k] [CharP k ℓ]
    [Algebra (ZMod ℓ) k] [Algebra.IsAlgebraic (ZMod ℓ) k]
    {R M Z : Type} [Group R] [AddCommGroup M] [Module k M] [AddCommGroup Z] [Module k Z]
    {D₀ : Inversion.Evaluation k M Z} {A : Inversion.Action D₀ R} [Group.FG A.Δ]
    {s₀ u₀ : A.Δ} (plane : Dihedral.Plane A s₀ u₀)
    (i : lattice ((T).diagonal u) U →* A.Δ)
    {S₀ S₁ : Subgroup (B.hermitian (sig.diagonal m)).group}
    (central₀ : ∀ z : lattice ((T).diagonal u) U, z.val ∈ S₀ → Commute (i z) s₀)
    (central₁ : ∀ z : lattice ((T).diagonal u) U, z.val ∈ S₁ → Commute (i z) (u₀*s₀))
    (g : (B.hermitian (sig.diagonal m)).group) (conj : ∀ z ∈ S₀, g*z*g⁻¹ ∈ S₁)
    {p : ℕ} [Fact p.Prime] (large : 3 < p)
    {X V G : Type} [TopologicalSpace X] [Zero X] [AddCommGroup V] [Module k V] [Group G]
    (block : Dihedral.Cyclic.Block p (adelic ((T).diagonal u) S₀) X)
    (level : block.level (Dihedral.Cyclic.stdDiag p) ≤ sublevel ((T).diagonal u) S₀ U)
    (data : Dihedral.Cyclic.DegreePrime block (Arithmetic.diagonal ((T).diagonal u) S₀)
      (plane.lineCharacter.comp (Dihedral.Plane.onSubgroup i S₀)) V G) :
    let ρ := isometryDiagonal sig (PositiveNorms.model norms hd σ) dim
    let C := (congruence ρ U cp).ker
    Nonempty (Ab C ≃ₜ+ ZMod 2) ∧ Infinite C ∧
      (∃ q : C →* Dihedral.Target ℓ, Continuous q ∧ Function.Surjective q) ∧
      ∃ f : (commutator C).topologicalClosure →* Multiplicative (ℕ → ZMod ℓ),
        Continuous f ∧ Function.Surjective f := by
  exact odd_theta_quotients sig dim hd r higher division split surface ι forms U cp
    (ℓ := ℓ) plane i central₀ central₁ g conj
    (Dihedral.Cyclic.cyclic_test plane i S₀ block large level data)

end
end ACSP.Arithmetic
