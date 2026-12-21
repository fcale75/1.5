import ACSP.MarkedExtension
import Mathlib.Algebra.BigOperators.Module

/-!
# Neighbor sums on functions on the finite adeles

A sum of right translations has a definite effect on the two signs.
For left invariant locally constant functions, strong approximation
turns invariance at p into invariance under norm-one elements elsewhere.
-/
namespace ACSP.ClassSet

variable {A G T k : Type*} [Group A] [Group G] [Group T] [Field k]
    {Γ U : Subgroup A} {Δ : Subgroup T} {e : T →* A} {i : G →* T}
    {ε : A → Bool} {b : T → k} {x : A → k}

def neighbors (k : Type*) [Field k] (S : Finset A) : (A → k) →ₗ[k] A → k where
  toFun f a := ∑ d ∈ S, f (a*d)
  map_add' := by intro f g; ext a; simp [Finset.sum_add_distrib]
  map_smul' := by intro c f; ext a; simp [Finset.mul_sum]

theorem commute {a : A} {S : Finset A} (apart : ∀ d ∈ S, d*a = a*d) (f : A → k) :
    neighbors k S (right k a f) = right k a (neighbors k S f) := by
  ext z
  change ∑ d ∈ S, f (z*d*a) = ∑ d ∈ S, f (z*a*d)
  exact Finset.sum_congr rfl fun d hd => by rw [mul_assoc,apart d hd,mul_assoc]

theorem move_sign (sgn : Sign e Γ ε) {S : Finset A} {s : Bool}
    (same : ∀ d ∈ S, ε d = s) (t : Bool) (f : A → k) :
    project k ε t (neighbors k S f) = neighbors k S (project k ε (t ^^ s) f) := by
  ext a
  change (if ε a = t then ∑ d ∈ S, f (a*d) else 0) =
    ∑ d ∈ S, if ε (a*d) = (t ^^ s) then f (a*d) else 0
  have aux : (∑ d ∈ S, if ε a = t then f (a*d) else 0) =
      (if ε a = t then ∑ d ∈ S, f (a*d) else 0) := by rw [Finset.sum_ite_irrel]; simp
  rw [← aux]
  apply Finset.sum_congr rfl
  intro d hd
  rw [sgn.mul,same d hd]
  have eq : ((ε a ^^ s) = (t ^^ s)) ↔ ε a = t := by
    cases ε a <;> cases t <;> cases s <;> decide
  simp only [eq]

variable [TopologicalSpace A] [IsTopologicalGroup A]

theorem Extends.lc (ex : Extends e Γ U b x) (op : IsOpen (U : Set A)) :
    IsLocallyConstant x := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro a
  have near : ContinuousAt (fun z : A => a⁻¹*z) a :=
    (continuous_const.mul continuous_id).continuousAt
  have h := near.eventually (op.eventually_mem (show a⁻¹*a ∈ (U : Set A) by simp))
  exact h.mono fun z hz => by simpa using ex.invariant Γ.one_mem hz a

theorem locally_constant (lc : IsLocallyConstant x) (S : Finset A) :
    IsLocallyConstant (neighbors k S x) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have eq : neighbors k ∅ x = (fun _ => 0) := by ext a; simp [neighbors]
    rw [eq]
    exact IsLocallyConstant.const _
  | @insert d S hd ih =>
    have eq : neighbors k (insert d S) x = (x ∘ (fun a => a*d)) + neighbors k S x := by
      ext a
      simp [neighbors,Finset.sum_insert hd]
    rw [eq]
    exact (lc.comp_continuous (continuous_id.mul continuous_const)).add ih

variable [TopologicalSpace T]

structure Approximation (e : T →* A) (i : G →* T) (Δ : Subgroup T) (Γ : Subgroup A) : Prop where
  continuous : Continuous e
  rational : ∀ δ ∈ Δ, e δ ∈ Γ
  normal : ∀ a : A, ∀ t, ∃ t', e t' * a = a * e t
  normal_p : ∀ a : A, ∀ g, ∃ g', e (i g) * a = a * e (i g')
  strong : Dense {t : T | ∃ δ ∈ Δ, ∃ g, t = δ * i g}

/-- The density argument applies to the neighbor of the extended vector.
No invariance property is imposed on arbitrary functions on A. -/
theorem fixed_away (ap : Approximation e i Δ Γ) (ex : Extends e Γ U b x)
    (op : IsOpen (U : Set A)) (S : Finset A)
    (fixed : ∀ g, action k (e.comp i) g (neighbors k S x) = neighbors k S x)
    (u : T) : right k (e u) (neighbors k S x) = neighbors k S x := by
  funext a
  obtain ⟨t,ht⟩ := ap.normal a u
  let y := neighbors k S x
  have lc : IsLocallyConstant (fun t => y (e t * a)) :=
    (locally_constant (ex.lc op) S).comp_continuous (ap.continuous.mul continuous_const)
  obtain ⟨z,hz,δ,hδ,g,rfl⟩ := ap.strong.inter_open_nonempty _
    (lc.isOpen_fiber (y (e t * a))) ⟨t,rfl⟩
  change y (a * e u) = y a
  change y (e (δ*i g) * a) = y (e t * a) at hz
  obtain ⟨g',hp⟩ := ap.normal_p a g
  rw [← ht,← hz,map_mul,mul_assoc,hp]
  have inv : y (a*e (i g')) = y a := congrFun (fixed g') a
  rw [← inv]
  change ∑ d ∈ S, x (e δ * (a * e (i g')) * d) =
    ∑ d ∈ S, x (a * e (i g') * d)
  apply Finset.sum_congr rfl
  intro d _
  simpa [mul_assoc] using ex.invariant (ap.rational δ hδ) U.one_mem (a * e (i g') * d)

end ACSP.ClassSet
