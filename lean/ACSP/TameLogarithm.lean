import ACSP.ConductorColumns

/-! # Inertia invariants of a Weil–Deligne representation

The tame logarithm is nonzero on the kernel of every finite quotient.
Thus the inertia invariants of the original representation have to be
killed by N. No such condition enters the positive ramification terms. -/
namespace ACSP.LocalGroups
open Topology Filter NumberField IsDedekindDomain Matrix ClassSet FiniteIdeles Hecke
open Hermitian Hermitian.QuaternionModel Weil Picard OddDivision LocalInertia
open Arithmetic Arithmetic.FiniteIsometries Arithmetic.FiniteIsometries.SplitReduction
open scoped NumberField.AdeleRing
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
variable {F : Type} [Field F] [NumberField F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "K₂" => PadicAlgCl 2

open scoped Matrix
open QuadraticForms
variable {v : HeightOneSpectrum (𝓞 F)}
local notation "K" => v.adicCompletion F
local notation "G" => GL (Fin 2) ℂ
local notation "M" => Matrix (Fin 2) (Fin 2) ℂ



variable (P : LocalOperators v)

def LocalOperators.columns (S : Set (Galois (K))) (useN : Prop) :
    Submodule ℂ (Fin 2 → ℂ) where
  carrier := {x | (∀ g : inertia (K), g.val ∈ S → (P.inertial g).val *ᵥ x = x) ∧
    (useN → P.monodromy *ᵥ x = 0)}
  zero_mem' := ⟨fun _ _ => mulVec_zero _,fun _ => mulVec_zero _⟩
  add_mem' := fun {x y} hx hy => ⟨fun g h => by rw [mulVec_add,hx.1 g h,hy.1 g h],
    fun h => by rw [mulVec_add,hx.2 h,hy.2 h,add_zero]⟩
  smul_mem' := fun a x hx => ⟨fun g h => by rw [mulVec_smul,hx.1 g h],
    fun h => by rw [mulVec_smul,hx.2 h,smul_zero]⟩

structure TameLog (v : Pl) where
  t : inertia (v.adicCompletion F) → ℂ
  pow : ∀ g (n : ℕ), t (g^n) = (n:ℂ) * t g
  nz : ∃ g, t g ≠ 0
  wildZero : ∀ g : inertia (v.adicCompletion F), g.val ∈ wild (v.adicCompletion F) → t g = 0

theorem TameLog.kernel (t : TameLog v) :
    ∃ g, P.inertial g = 1 ∧ t.t g ≠ 0 := by
  obtain ⟨g,nz⟩ := t.nz
  let _ := P.finite
  let n := Nat.card P.inertial.range
  have pos : 0 < n := Nat.card_pos
  refine ⟨g^n,?_,by rw [t.pow]; exact mul_ne_zero (by exact_mod_cast pos.ne') nz⟩
  rw [map_pow]
  exact congrArg Subtype.val (pow_card_eq_one' (x := P.inertial.rangeRestrict g))

def LocalOperators.withTame (t : TameLog v) (g : inertia (K)) : M :=
  (P.inertial g).val * (1 + t.t g • P.monodromy)

theorem LocalOperators.invariants (t : TameLog v) (x : Fin 2 → ℂ) :
    (∀ g, P.withTame t g *ᵥ x = x) ↔ x ∈ P.columns (inertia (K)) True := by
  have calcN (h : P.monodromy *ᵥ x = 0) (g : inertia (K)) :
      P.withTame t g *ᵥ x = (P.inertial g).val *ᵥ x := by
    rw [withTame,← mulVec_mulVec,add_mulVec,one_mulVec,smul_mulVec,h,smul_zero,add_zero]
  constructor
  · intro fix
    obtain ⟨g,hg,nz⟩ := t.kernel P
    have h := fix g
    rw [withTame,hg,Units.val_one,Matrix.one_mul,add_mulVec,one_mulVec,smul_mulVec,
      add_eq_left,smul_eq_zero] at h
    have kill := h.resolve_left nz
    exact ⟨fun i _ => (calcN kill i).symm.trans (fix i),fun _ => kill⟩
  intro h g
  exact (calcN (h.2 trivial) g).trans (h.1 g g.property)

end
end ACSP.LocalGroups
