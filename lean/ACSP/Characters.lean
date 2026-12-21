import Mathlib.Algebra.Module.CharacterModule
import Mathlib.GroupTheory.IsPerfect
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Topology.Algebra.Nonarchimedean.TotallyDisconnected
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Algebra.Group.Compact
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Tactic.Abel
import Mathlib.Topology.Instances.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# The final step of Theorem B

Take A to be the profinite abelianization and Γ a perfect group acting on it
(e.g. the rational points acting by conjugation). Work with the discrete rational
circle. Locally constant characters on a compact group have finite image.
-/

namespace ACSP.Characters

abbrev Tor := AddCircle (1 : ℚ)

variable {A : Type*} [AddCommGroup A] [TopologicalSpace A]
variable (Γ : Type*) [Group Γ] [DistribMulAction Γ A]

def Fixed (f : A →+ Tor) : Prop := ∀ (g : Γ) (x : A), f (g • x) = f x

omit [TopologicalSpace A] in
/-- A perfect group cannot translate a character by invariant characters. -/
theorem fixed_of_fixed_differences [Group.IsPerfect Γ] (f : A →+ Tor)
    (hd : ∀ (g h : Γ) (x : A), f (g • h • x) - f (h • x) = f (g • x) - f x) :
    Fixed Γ f := by
  intro g x
  let d : Γ →* Multiplicative Tor := {
    toFun := fun s => Multiplicative.ofAdd (f (s • x) - f x)
    map_one' := by simp
    map_mul' := by
      intro u v
      rw [mul_smul, ← ofAdd_add, ← hd u v x, sub_add_sub_cancel] }
  have h : d g = 1 :=
    Abelianization.commutator_subset_ker d Group.IsPerfect.mem_commutator
  exact sub_eq_zero.mp (Multiplicative.ofAdd.injective h)

variable [Group.IsPerfect Γ] [ContinuousConstSMul Γ A]

/-- The input from the exclusion of new classes, expressed prime by prime. -/
def PrimeFixed : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ f : A →+ Tor, IsLocallyConstant f →
    (∀ a, p • f a = 0) → Fixed Γ f

/-- This is precisely the fixed-character condition on the prime fields. -/
def ModPFixed : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ f : A →+ ZMod p, IsLocallyConstant f →
    ∀ (g : Γ) (x : A), f (g • x) = f x

omit [Group.IsPerfect Γ] [ContinuousConstSMul Γ A] in
private theorem fixed_vector (h : ModPFixed (A := A) Γ)
    (p : ℕ) [hp : Fact p.Prime] {W : Type*} [AddCommGroup W] [inst : Module (ZMod p) W]
    (q : A →+ W) (lc : IsLocallyConstant q) (g : Γ) (x : A) :
    q (g • x) = q x := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff (ZMod p) (q (g • x) - q x)).mp
  intro u
  rw [map_sub, sub_eq_zero]
  exact h p hp.out (u.toAddMonoidHom.comp q) (lc.comp u) g x

omit [Group.IsPerfect Γ] [ContinuousConstSMul Γ A] in
theorem prime_of_mod_p (h : ModPFixed (A := A) Γ) : PrimeFixed (A := A) Γ := by
  intro p hp f lc killed g x
  let hpFact : Fact p.Prime := ⟨hp⟩
  let vectorSpace : Module (ZMod p) f.range := AddCommGroup.zmodModule (by
    rintro ⟨y,a,rfl⟩
    exact Subtype.ext (killed a))
  have lr : IsLocallyConstant f.rangeRestrict := by
    apply (IsLocallyConstant.iff_exists_open _).mpr
    intro a
    obtain ⟨U,op,mem,eq⟩ := lc.exists_open a
    exact ⟨U,op,mem,fun b hb => Subtype.ext (eq b hb)⟩
  exact congrArg Subtype.val (fixed_vector Γ h p (W := ↥f.range) (inst := vectorSpace) f.rangeRestrict lr g x)

private theorem of_exponent (h : PrimeFixed (A := A) Γ) (n : ℕ) (pos : 0 < n)
    (f : A →+ Tor) (lc : IsLocallyConstant f) (ord : ∀ x, n • f x = 0) :
    Fixed Γ f := by
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    by_cases one : n = 1
    · subst n
      simp only [one_smul] at ord
      intro g x
      rw [ord, ord]
    obtain ⟨p,hp,m,rfl⟩ := Nat.exists_prime_and_dvd one
    have mpos : 0 < m := Nat.pos_of_ne_zero (by intro hm; simp [hm] at pos)
    have sm : m < p*m := by
      simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt mpos
    have hf : Fixed Γ (p • f) :=
      ih m sm mpos (p • f) (lc.comp (p • ·)) (by
        intro a
        change m • p • f a = 0
        rw [← mul_smul, Nat.mul_comm]
        exact ord a)
    apply fixed_of_fixed_differences Γ f
    intro g
    let d := f.comp (DistribMulAction.toAddEquiv A g).toAddMonoidHom - f
    have ld : IsLocallyConstant d := (lc.comp_continuous (continuous_const_smul g)).sub lc
    have pd : ∀ a, p • d a = 0 := by
      intro a
      change p • (f (g • a) - f a) = 0
      rw [smul_sub, sub_eq_zero]
      exact hf g a
    exact h p hp d ld pd

variable [CompactSpace A]

theorem all_fixed (h : PrimeFixed (A := A) Γ) (f : A →+ Tor) (lc : IsLocallyConstant f) :
    Fixed Γ f := by
  let : Finite f.range := lc.range_finite
  apply of_exponent Γ h (Nat.card f.range) Nat.card_pos f lc
  intro a
  have eq : Nat.card f.range • f.rangeRestrict a = 0 := card_nsmul_eq_zero'
  exact congrArg Subtype.val eq

variable [T2Space A] [NonarchimedeanAddGroup A]

omit [CompactSpace A] in
/-- Continuous finite characters distinguish points. Pass to one open quotient
and use Mathlib's Q/Z dual of an additive group. -/
theorem separate {x : A} (hx : x ≠ 0) :
    ∃ f : A →+ Tor, IsLocallyConstant f ∧ f x ≠ 0 := by
  obtain ⟨U, hu⟩ := NonarchimedeanAddGroup.is_nonarchimedean ({x}ᶜ : Set A)
    (isOpen_compl_singleton.mem_nhds (show 0 ∈ ({x}ᶜ : Set A) from hx.symm))
  let N := U.toAddSubgroup
  let q := QuotientAddGroup.mk' N
  let : DiscreteTopology (A ⧸ N) := QuotientAddGroup.discreteTopology U.isOpen
  have qx : q x ≠ 0 := by
    intro eq
    exact hu ((QuotientAddGroup.eq_zero_iff (N := N) x).mp eq) rfl
  obtain ⟨χ, hχ⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero qx
  let c : (A ⧸ N) →+ Tor := χ
  have cq : Continuous q := QuotientAddGroup.continuous_mk
  exact ⟨c.comp q, (IsLocallyConstant.of_discrete c).comp_continuous cq, hχ⟩

/-- The metaplectic calculation supplies the sign and says that invariant
characters vanish on its kernel. The only further input is prime torsion. -/
theorem sign_iso (h : ModPFixed (A := A) Γ)
    (κ : A →+ ZMod 2) (cont : Continuous κ) (onto : Function.Surjective κ)
    (metaplectic : ∀ f : A →+ Tor, IsLocallyConstant f → Fixed Γ f →
      ∀ x, κ x = 0 → f x = 0) :
    ∃ e : A ≃ₜ+ ZMod 2, ∀ x, e x = κ x := by
  have inj : Function.Injective κ := by
    intro x y eq
    apply sub_eq_zero.mp
    by_contra bad
    obtain ⟨f, lc, hn⟩ := separate bad
    exact hn (metaplectic f lc (all_fixed Γ (prime_of_mod_p Γ h) f lc) _ (by rw [map_sub, eq, sub_self]))
  let e := AddEquiv.ofBijective κ ⟨inj, onto⟩
  exact ⟨⟨e, cont, continuous_of_discreteTopology⟩, fun _ => rfl⟩

end ACSP.Characters

