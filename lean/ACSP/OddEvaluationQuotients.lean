import ACSP.DihedralCommutator
import ACSP.PlaneRestriction
import ACSP.OddACSPNotCSP

/-! # Odd ramification with an evaluation sequence and one hyperplane character -/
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
theorem odd_evaluation_quotients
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
    (persist : ∀ V : Set (N).H, IsOpen V → 1 ∈ V →
      ∃ z : lattice ((T).diagonal u) U, z.val ∈ S₀ ∧ ((T).diagonal u) z.val ∈ V ∧
        A.classes (i z) ≠ 1) :
    let ρ := isometryDiagonal sig (PositiveNorms.model norms hd σ) dim
    let C := (congruence ρ U cp).ker
    Nonempty (Ab C ≃ₜ+ ZMod 2) ∧ Infinite C ∧
      (∃ q : C →* Dihedral.Target ℓ, Continuous q ∧ Function.Surjective q) ∧
      ∃ f : (commutator C).topologicalClosure →* Multiplicative (ℕ → ZMod ℓ),
        Continuous f ∧ Function.Surjective f := by
  obtain ⟨b,hb⟩ := ((mem_cofinite.mp higher).image below).bddAbove
  obtain ⟨t,ht,gt,_,⟨x⟩⟩ := further_place B 2 b
  have eq : t = below x.prime := (Nat.prime_dvd_prime_iff_eq ht.out (below_prime x.prime)).mp
    ((EmbeddingPrime.nat_mem x.σ _).mp (below_mem x.prime))
  have away : TrivialAbAway ((T).diagonal u) x.prime := by
    by_contra bad
    apply gt.not_ge
    rw [eq]
    exact hb ⟨x.prime,fun ok => bad (ok ⟨t,ht,x.field,x.field_ct,x.field_symm_ct⟩),rfl⟩
  have ambientAb : FiniteAbAway ((T).diagonal u) x.prime := by
    obtain ⟨V,cv,sub⟩ := away
    exact ⟨V,cv,inferInstance⟩
  let norm := PositiveNorms.model norms hd σ
  have neg : σ (sig.diagonal m (Sum.inl 0)).val < 0 := sig.2.1
  have pos : 0 < σ (sig.diagonal m (Sum.inl 1)).val := by
    change 0 < σ 1
    rw [map_one]
    exact zero_lt_one
  have dense := strong_indefinite (d := sig.diagonal m)
    (i := Sum.inl 0) (j := Sum.inl 1) norm neg pos
  have orbits := (ambientAb.abelian dense.dense (no_finite_images B (sig.diagonal m) norm)).orbits
  have h := odd_orbit_prime sig dim hd r x division split surface ι forms U cp orbits
  have bound := degree_one_abelian_bound B (sig.diagonal m) U cp h
    (higher.mono fun v ok hv => ok ⟨below v,hv.2.2.1⟩)
  obtain ⟨κ,lc,⟨pair⟩⟩ := plane.restrict_pair cp i (ZMod ℓ) h bound
    central₀ central₁ g conj persist
  obtain ⟨ab,inf,q,ct,sur⟩ := odd_acsp_not_csp sig dim hd r higher division split surface
    ι forms U cp (ℓ := ℓ) lc pair
  exact ⟨ab,inf,⟨q,ct,sur⟩,Dihedral.closed_commutator_quotient q ct sur⟩

end
end ACSP.Arithmetic
