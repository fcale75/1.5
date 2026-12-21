import ACSP.SignFromInvariance
import ACSP.OddOrbitOrder
import ACSP.OddAbelianDichotomy

/-! # ACSP and failure of CSP at odd ramification under the affine hypotheses

The sign of the affine action supplies the lower bound two. Its invariance
follows from the proof of Theorem B. No global metaplectic order is used.
-/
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
theorem odd_acsp_not_csp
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
    {κ : (p ((T).diagonal u) U).ker →* ℤˣ} (lc : IsLocallyConstant κ)
    {L₀ L₁ : Subgroup (p ((T).diagonal u) U).ker}
    (pair : Dihedral.Pair κ L₀ L₁ k) :
    let ρ := isometryDiagonal sig (PositiveNorms.model norms hd σ) dim
    let C := (congruence ρ U cp).ker
    Nonempty (Ab C ≃ₜ+ ZMod 2) ∧ Infinite C ∧
      ∃ q : C →* Dihedral.Target ℓ, Continuous q ∧ Function.Surjective q := by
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
  have small := degree_one_dichotomy B (sig.diagonal m) U cp h
    (higher.mono fun v ok hv => ok ⟨below v,hv.2.2.1⟩) (sig.coordinates norm dim).symm
  obtain ⟨_,q,ct,sur,_⟩ := Dihedral.quaternionic_quotient sig m hd ℓ U cp lc
    (h.fixes_sign cp κ lc) pair
  let j := (change_kernel ((T).diagonal u) U cp (sig.coordinates norm dim).symm).some
  let e := j.trans (kernelEquiv ((T).diagonal u) U cp)
  obtain ⟨s₀,_,hs⟩ := pair.sign₀
  have ab := small.of_sign (κ.comp e.toMulEquiv.toMonoidHom)
    (lc.comp_continuous e.continuous) (e.symm s₀)
    (show κ (e (e.symm s₀)) = -1 by rw [e.apply_symm_apply,hs])
  have := Dihedral.infinite_target ℓ
  exact ⟨ab,Infinite.of_surjective (q ∘ j) (sur.comp j.surjective),
    q.comp j.toMulEquiv.toMonoidHom,ct.comp j.continuous,sur.comp j.surjective⟩

end
end ACSP.Arithmetic
