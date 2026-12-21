import ACSP.TwoAffineReflections
import ACSP.LatticeTheorem
import ACSP.IsometryFiniteImages
import ACSP.SignaturePerfect

/-! # The quotient of the congruence kernel from an affine action -/
namespace ACSP.Arithmetic.Dihedral
open Topology Kernel
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section


variable {E G : Type} [Group E] [Group G]
    [TopologicalSpace E] [IsTopologicalGroup E] [TopologicalSpace G]
    (π : E →* G) (onto : Function.Surjective π) (op : IsOpenMap π)
    (trivial : ∀ {B : Type} [Group B] [Finite B] (f : G →* B),
      IsClosed (f.ker : Set G) → ∀ x, f x = 1)
    (perf : Dense (commutator E : Set E))

variable {κ : π.ker →* ℤˣ}

variable {k : Type} [Field k] {H J : Subgroup π.ker}

include onto op trivial perf in
theorem quotient_of_pair (r : ℕ) [Fact r.Prime] [Fact (2 < r)] [CharP k r]
    [CompactSpace π.ker] (lc : IsLocallyConstant κ)
    (inv : ∀ (g : E) (c : π.ker), κ (g • c) = κ c) (d : Pair κ H J k) :
    ∃ q : π.ker →* Target r, Continuous q ∧ Function.Surjective q ∧
      ∀ c, (q c).right = κ c := by
  have : CompactSpace κ.ker := isCompact_iff_compactSpace.mp (lc.isClosed_fiber 1).isCompact
  obtain ⟨s,neg,b,n,move⟩ := d.translation r
  obtain ⟨z,full⟩ := all_translations
    (infinite_translations π onto op trivial perf inv s neg b n move)
  exact ⟨combine z,continuous_combine lc z,onto_combine s neg z full,fun _ => rfl⟩

theorem infinite_target (r : ℕ) [Fact r.Prime] : Infinite (Target r) :=
  Infinite.of_injective (fun a : ℕ → ZMod r =>
    (⟨Multiplicative.ofAdd a,1⟩ : Target r)) (fun _ _ h =>
      congrArg (fun z : Target r => z.left.toAdd) h)

open Hermitian Hermitian.QuaternionModel NumberField IsDedekindDomain Module
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper

variable {F D W : Type} [Field F] [NumberField F] [IsTotallyReal F] [DivisionRing D]
    [StarRing D] [Algebra F D] [CharZero D] [AddCommGroup W] [Module D W]
    {B : QuaternionModel F D} {h : Form D W} {σ : F →+* ℝ} {e : W} {a : F}
    (sig : Signature h σ e a) (m : ℕ)
local notation "L" => FiniteIsometries.groups B (sig.diagonal m)
local notation "δ" => FiniteIsometries.diagonal B (sig.diagonal m)

set_option maxHeartbeats 1000000 in
theorem quaternionic_quotient (hd : B.definite) (r : ℕ) [Fact r.Prime] [Fact (2 < r)]
    [CharP k r] (U : OpenSubgroup (L).H) (cp : IsCompact (U : Set (L).H))
    {κ : (p (δ) U).ker →* ℤˣ}
    (lc : IsLocallyConstant κ)
    (inv : ∀ (g : GroupOf (δ) U) (c : (p (δ) U).ker), κ (g • c) = κ c)
    {H J : Subgroup (p (δ) U).ker} (d : Pair κ H J k) :
    Infinite (congruence (δ) U cp).ker ∧
      ∃ q : (congruence (δ) U cp).ker →* Target r, Continuous q ∧ Function.Surjective q ∧
        ∀ c, (q c).right = κ (kernelEquiv (δ) U cp c) := by
  have := FiniteIsometries.signature_perfect B hd sig m
  let norm := PositiveNorms.model (QuadraticForms.reduced_norm F) hd σ
  have neg : σ (sig.diagonal m (Sum.inl 0)).val < 0 := sig.2.1
  have pos : 0 < σ (sig.diagonal m (Sum.inl 1)).val := by
    change 0 < σ 1
    rw [map_one]
    exact zero_lt_one
  have dense := FiniteIsometries.strong_indefinite (d := sig.diagonal m)
    (i := Sum.inl 0) (j := Sum.inl 1) norm neg pos
  obtain ⟨onto,op,_⟩ := properties (δ) U cp dense.dense
  have := compact_kernel (δ) U cp
  have perf := dense_commutator_of_rational (rational_dense (δ) (cosetAction (δ) U))
  have small := FiniteIsometries.no_finite_images B (sig.diagonal m) norm
  obtain ⟨q,ct,sur,sign⟩ := quotient_of_pair (p (δ) U) onto op
    (fun f cl => small.trivial f cl) perf r lc inv d
  let j := kernelEquiv (δ) U cp
  have := infinite_target r
  exact ⟨Infinite.of_surjective (q ∘ j) (sur.comp j.surjective),
    q.comp j.toMulEquiv.toMonoidHom,ct.comp j.continuous,sur.comp j.surjective,
    fun c => sign (j c)⟩

end
end ACSP.Arithmetic.Dihedral
