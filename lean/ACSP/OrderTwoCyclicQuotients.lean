import ACSP.OddCyclicQuotients
import ACSP.OrderTwoInvariance

/-! # Cyclic isogenies and the nonabelian quotient given the conclusion of Theorem B -/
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
local notation "u" => FiniteIsometries.standard B (sig.diagonal m)



variable (hd : B.definite)
local notation "norms" => QuadraticForms.reduced_norm F

open FiniteIsometries


set_option maxHeartbeats 2600000 in
theorem cyclic_quotients_of_order_two
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H))
    (ab : Nonempty (Ab (congruence
      (isometryDiagonal sig (PositiveNorms.model norms hd σ) dim) U cp).ker ≃ₜ+ ZMod 2))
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
    Infinite C ∧
      (∃ q : C →* Dihedral.Target ℓ, Continuous q ∧ Function.Surjective q) ∧
      ∃ f : (commutator C).topologicalClosure →* Multiplicative (ℕ → ZMod ℓ),
        Continuous f ∧ Function.Surjective f := by
  let norm := PositiveNorms.model norms hd σ
  let j := (change_kernel ((T).diagonal u) U cp (sig.coordinates norm dim).symm).some
  let e := (abEquiv j).symm.trans ab.some
  have size : Nat.card (Ab (congruence ((T).diagonal u) U cp).ker) = 2 := by
    rw [Nat.card_congr e.toEquiv,Nat.card_eq_fintype_card,ZMod.card]
  have neg : σ (sig.diagonal m (Sum.inl 0)).val < 0 := sig.2.1
  have pos : 0 < σ (sig.diagonal m (Sum.inl 1)).val := by
    change 0 < σ 1
    rw [map_one]
    exact zero_lt_one
  have dense := strong_indefinite (d := sig.diagonal m)
    (i := Sum.inl 0) (j := Sum.inl 1) norm neg pos
  have h := prime_of_order_two cp (signature_perfect B hd sig m) dense.dense e
  have : NeZero (2 : k) := by
    have lt := Fact.out (p := 2 < ℓ)
    refine ⟨fun z => lt.not_ge (Nat.le_of_dvd (by decide) ?_)⟩
    exact (CharP.cast_eq_zero_iff k ℓ 2).mp (by simpa using z)
  have test := Dihedral.Cyclic.cyclic_test plane i S₀ block large level data
  obtain ⟨κ,lc,⟨pair⟩⟩ := plane.restrict_pair cp i (ZMod ℓ) h (dvd_of_eq size)
    central₀ central₁ g conj (plane.persistence i S₀ test)
  obtain ⟨_,q,ct,sur,_⟩ := Dihedral.quaternionic_quotient sig m hd ℓ U cp lc
    (h.fixes_sign cp κ lc) pair
  have := Dihedral.infinite_target ℓ
  let q' := q.comp j.toMulEquiv.toMonoidHom
  have ct' : Continuous q' := ct.comp j.continuous
  have sur' : Function.Surjective q' := sur.comp j.surjective
  exact ⟨Infinite.of_surjective q' sur',⟨q',ct',sur'⟩,
    Dihedral.closed_commutator_quotient q' ct' sur'⟩

end
end ACSP.Arithmetic
