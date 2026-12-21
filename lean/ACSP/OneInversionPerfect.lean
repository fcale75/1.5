import ACSP.FiniteIsometryPerfect
import ACSP.PerfectByReversal

/-! # Perfectness from quadratic characters at one level

If the abelianization has bounded 2-power exponent, quadratic characters
detect whether it is trivial. Strong approximation and local perfectness
kill every such character whose kernel contains a congruence subgroup.
-/
namespace ACSP.Arithmetic
open Topology Characters
open scoped commutatorElement
noncomputable section

variable {R G : Type} [Group R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {ρ : R →* G}

theorem dense_image_commutator (dense : DenseRange ρ) (perf : Dense (commutator G : Set G)) :
    Dense ((commutator R).map ρ : Set G) := by
  have le : commutator G ≤ adelic ρ (commutator R) := by
    rw [commutator_def]
    apply Subgroup.commutator_le.mpr
    intro x _ y _
    let c : G × G → G := fun z => ⁅z.1,z.2⁆
    have ct : Continuous c := by
      simp only [c,commutatorElement_def]
      fun_prop
    suffices ∀ z : G × G, c z ∈ adelic ρ (commutator R) from this (x,y)
    intro t
    refine (dense.prodMap dense).induction_on t
      ((Subgroup.isClosed_topologicalClosure _).preimage ct) ?_
    intro z
    apply Subgroup.le_topologicalClosure
    exact ⟨⁅z.1,z.2⁆,Subgroup.commutator_mem_commutator
      (Subgroup.mem_top _) (Subgroup.mem_top _),map_commutatorElement ρ _ _⟩
  exact fun x => closure_minimal le (Subgroup.isClosed_topologicalClosure _) (perf x)

/-- Only the restrictions of rational quadratic characters are tested. -/
def QuadraticCongruence (ρ : R →* G) : Prop :=
  ∀ f : R →* Multiplicative Tor, (∀ x, f x ^ 2 = 1) →
    ∃ W : OpenSubgroup G, ∀ x, ρ x ∈ W → f x = 1

theorem quadratic_trivial (dense : DenseRange ρ) (perf : Dense (commutator G : Set G))
    (cong : QuadraticCongruence ρ) (f : R →* Multiplicative Tor) (two : ∀ x, f x ^ 2 = 1)
    (x : R) : f x = 1 := by
  obtain ⟨W,hW⟩ := cong f two
  obtain ⟨_,hx,y,hy,rfl⟩ := mem_closure_iff.mp (dense_image_commutator dense perf (ρ x))
    {z | z⁻¹ * ρ x ∈ W} (W.isOpen.preimage (continuous_inv.mul continuous_const)) (by simp)
  have le : commutator R ≤ f.ker := by
    rw [commutator_def]
    apply Subgroup.commutator_le.mpr
    intro a _ b _
    rw [MonoidHom.mem_ker,map_commutatorElement,commutatorElement_eq_one_iff_mul_comm,mul_comm]
  have h := hW (y⁻¹*x) (by rw [map_mul,map_inv]; exact hx)
  rwa [map_mul,map_inv,MonoidHom.mem_ker.mp (le hy),inv_one,one_mul] at h

theorem perfect_of_quadratic (dense : DenseRange ρ) (perf : Dense (commutator G : Set G))
    (cong : QuadraticCongruence ρ) (n : ℕ)
    (bound : ∀ f : R →* Multiplicative Tor, ∀ x, f x ^ (2^n : ℕ) = 1) :
    Group.IsPerfect R := by
  have kill (k : ℕ) (f : R →* Multiplicative Tor)
      (h : ∀ x, f x ^ (2^k : ℕ) = 1) : ∀ x, f x = 1 := by
    induction k generalizing f with
    | zero => simpa using h
    | succ k ih =>
      apply quadratic_trivial dense perf cong
      apply ih ((powMonoidHom (α := Multiplicative Tor) 2).comp f)
      intro x
      change (f x ^ 2) ^ (2^k : ℕ) = 1
      rw [← pow_mul,← pow_succ']
      exact h x
  constructor
  rw [← Abelianization.ker_of]
  refine top_unique fun x _ => MonoidHom.mem_ker.mpr ?_
  by_contra ne
  have nonzero : Additive.ofMul (Abelianization.of x) ≠ 0 :=
    fun e => ne (Additive.ofMul.injective e)
  obtain ⟨χ,nz⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero nonzero
  let f := (AddMonoidHom.toMultiplicativeRight (χ : Additive (Abelianization R) →+ Tor)).comp
    Abelianization.of
  exact nz (Multiplicative.ofAdd.injective (kill n f (bound f) x))

theorem quadratic_of_level (H : Subgroup G) (U : OpenSubgroup G) (csp : InvertedCSP ρ H U) :
    QuadraticCongruence ρ := by
  intro f two
  have := torsion_character f (fun x => by rw [show 4 = 2*2 from rfl,pow_mul,two,one_pow])
  let g := f.rangeRestrict.comp ((U.toSubgroup ⊔ H).comap ρ).subtype
  obtain ⟨W,test⟩ := csp g.ker (Subgroup.finiteIndex_ker g)
  refine ⟨W ⊓ U,fun x hx => ?_⟩
  have mem : x ∈ (U.toSubgroup ⊔ H).comap ρ :=
    (le_sup_left : U.toSubgroup ≤ U.toSubgroup ⊔ H) hx.2
  have m := test ⟨x,mem⟩ ((le_sup_left : W.toSubgroup ≤ W.toSubgroup ⊔ H) hx.1)
  exact congrArg (fun a : f.range => a.val) (MonoidHom.mem_ker.mp m)

theorem InvertedAt.quadratic {ι : Type} {L : LocalGroups ι} {δ : R →* L.H}
    {v : ι} (h : InvertedAt δ v) : QuadraticCongruence δ := by
  obtain ⟨U,_,csp⟩ := h
  exact quadratic_of_level _ U csp

open Hermitian Hermitian.QuaternionModel NumberField

namespace FiniteIsometries
variable {F D I : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
  [Algebra F D] [CharZero D] [Fintype I] [DecidableEq I] {B : QuaternionModel F D} {d : I → Fˣ}

theorem rational_perfect_quadratic (hd : B.definite) (norms : PositiveNorms F)
    (size : 2 < Fintype.card I) {σ : F →+* ℝ} {i j : I}
    (neg : σ (d i).val < 0) (pos : 0 < σ (d j).val)
    (cong : QuadraticCongruence (diagonal B d)) : Group.IsPerfect (B.hermitian d).group := by
  have : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  by_cases iso : ∃ z, (B.hermitian d).h z z = 0 ∧ z ≠ 0
  · exact (B.isometry_normal d (Isotropic.normal B d iso)).1
  have dense := (strong_indefinite (d := d) (i := i) (j := j) (norms.model hd σ) neg pos).dense
  exact perfect_of_quadratic dense (dense_commutator B d (norms.model hd σ)) cong 2
    (Reversal.exponent_four norms hd (d := d) (fun x nx eq => iso ⟨x,eq,nx⟩) size)

end FiniteIsometries
end
end ACSP.Arithmetic
