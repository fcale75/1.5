import ACSP.HeckeDivision
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.BigOperators.Module

/-!
# Comparing two Hecke operators, with denominators

The comparison below is on the original vector over the residue field.
We deliberately allow a simultaneous eigenbasis in characteristic zero
whose span over the coefficient ring is a proper sublattice.
-/
namespace ACSP.Hecke

variable {R K k L V I Q W : Type*} [CommRing R] [IsDomain R] [Field K] [Field k]
  [Algebra R K] [IsFractionRing R K] [AddCommGroup L] [Module R L]
  [AddCommGroup V] [Module k V] [Finite I] [Group W]
  {σ : R →+* k} {red : L →ₛₗ[σ] V} {t : Q → V →ₗ[k] V}
  (D : Systems σ (algebraMap R K) red t I W)

/-- One denominator, chosen before either prime, suffices for v. -/
theorem sufficient_precision [DecidableEq I] (v : L) (b : I → L)
    (dual : ∀ i j, D.coord i (b j) = if i = j then 1 else 0) :
    ∃ d : R, d ≠ 0 ∧ ∀ q q' : Q,
      (∀ i, ∃ e : R, σ e = 0 ∧ D.eig i q' - D.eig i q = d * e) →
      t q' (red v) = t q (red v) := by
  classical
  let _ := Fintype.ofFinite I
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors R) (fun i => D.coord i v)
  have den : ∀ i, ∃ a : R, algebraMap R K a = algebraMap R K d.val * D.coord i v := by
    intro i
    obtain ⟨a,ha⟩ := hd i
    exact ⟨a, by simpa only [Algebra.smul_def] using ha⟩
  choose a ha using den
  refine ⟨d.val, nonZeroDivisors.ne_zero d.property, ?_⟩
  intro q q' matchAt
  choose e he diff using matchAt
  let w := ∑ j, (a j * e j) • b j
  have expand : D.T q' v - D.T q v = w := by
    apply sub_eq_zero.mp
    apply D.sep
    intro i
    have value : D.coord i w = algebraMap R K (a i * e i) := by
      unfold w
      rw [map_sum, Finset.sum_eq_single i]
      · rw [map_smulₛₗ, dual, ite_eq_left rfl, smul_eq_mul, mul_one]
      · intro j _ h
        rw [map_smulₛₗ, dual, ite_eq_right h.symm, smul_zero]
      · exact fun h => (h (Finset.mem_univ _)).elim
    rw [map_sub, map_sub, D.eigen, D.eigen, value, ← sub_mul, ← map_sub,
        diff i, map_mul, map_mul, ha i]
    ring
  rw [← D.reduce, ← D.reduce, ← sub_eq_zero, ← map_sub, expand]
  unfold w
  rw [map_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [map_smulₛₗ, map_mul, he, mul_zero, zero_smul]

/-- The finite Chebotarev input at one precision. Projecting to N forgets
the sign extension. The eigenvalue congruences factor through conjugacy
classes in N. An inertia element at p changes the sign alone. -/
structure FrobeniusData (sign : Q → Bool) (d : R) (F N : Type*) [Group F] [Group N] where
  frob : Q → F
  unram : F →* N
  epsilon : F → Bool
  mult : ∀ x y, epsilon (x*y) = (epsilon x ^^ epsilon y)
  at_prime : ∀ q, epsilon (frob q) = sign q
  ramified : ∃ a : F, unram a = 1 ∧ epsilon a = true
  chebotarev : ∀ a : F, ∃ q, IsConj a (frob q)
  traces : ∀ q q', IsConj (unram (frob q)) (unram (frob q')) →
    ∀ i, ∃ e : R, σ e = 0 ∧ D.eig i q' - D.eig i q = d * e

variable {F N : Type*} [Group F] [Group N]

omit [Finite I] [IsDomain R] [IsFractionRing R K] in
theorem match_prime {sign : Q → Bool} {d : R} (A : FrobeniusData D sign d F N) (q : Q) :
    ∃ q', sign q' = !(sign q) ∧
      ∀ i, ∃ e : R, σ e = 0 ∧ D.eig i q' - D.eig i q = d * e := by
  obtain ⟨a,ha,ea⟩ := A.ramified
  obtain ⟨q',h⟩ := A.chebotarev (a * A.frob q)
  have hc := A.unram.map_isConj h
  rw [map_mul, ha, one_mul] at hc
  refine ⟨q',?_,A.traces q q' hc⟩
  obtain ⟨g,e⟩ := isConj_iff.mp h
  have eq : g * (a * A.frob q) = A.frob q' * g := by rw [← e, mul_assoc _ g⁻¹, inv_mul_cancel, mul_one]
  have flip := congrArg A.epsilon eq
  rw [A.mult, A.mult a, A.mult, ea, A.at_prime, A.at_prime] at flip
  revert flip
  generalize A.epsilon g = b
  cases b <;> cases sign q <;> cases sign q' <;> decide

/-- The finite extensions are allowed to grow with the chosen denominator. -/
def AllPrecisions (sign : Q → Bool) : Prop :=
  ∀ d : R, d ≠ 0 → ∃ (F N : Type) (_ : Group F) (_ : Group N),
    Finite F ∧ Finite N ∧ Nonempty (FrobeniusData D sign d F N)

theorem paired_operators [DecidableEq I] (v : L) (b : I → L)
    (dual : ∀ i j, D.coord i (b j) = if i = j then 1 else 0)
    (sign : Q → Bool) (primes : AllPrecisions D sign) (q : Q) :
    ∃ q', sign q' = !(sign q) ∧ t q' (red v) = t q (red v) := by
  obtain ⟨d,nd,close⟩ := sufficient_precision D v b dual
  obtain ⟨F,N,_,_,_,_,⟨data⟩⟩ := primes d nd
  obtain ⟨q',s,h⟩ := match_prime D data q
  exact ⟨q',s,close q q' h⟩

end ACSP.Hecke
