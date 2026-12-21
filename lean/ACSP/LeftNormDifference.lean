import ACSP.SplitSystems

/-! # Comparing Hecke neighbors modulo functions of the norm

Left differences commute with every right translation. They also
preserve the two signs when the multiplier has norm one. If every
left difference is fixed by the first split group, perfectness gives
the same conclusion for the original function.
-/
namespace ACSP.ClassSet
open DoubleCoset Hecke
noncomputable section
variable {A G T k : Type} [Group A] [Group G] [Group T] [Field k]
    {e : T →* A} {i : G →* T} {Γ U : Subgroup A} {ε : A → Bool}

def leftDiff (k : Type) [Field k] (a : A) : (A → k) →ₗ[k] A → k :=
  LinearMap.funLeft k k (fun x => a*x) - LinearMap.id

theorem leftDiff_apply (a : A) (f : A → k) (x : A) :
    leftDiff k a f x = f (a*x) - f x := rfl

theorem leftDiff_commute (a b : A) (f : A → k) :
    leftDiff k a (right k b f) = right k b (leftDiff k a f) := by
  funext x
  change f (a*x*b) - f (x*b) = f (a*(x*b)) - f (x*b)
  rw [mul_assoc]

theorem leftDiff_sum (a : A) (S : Finset A) (f : A → k) :
    leftDiff k a (neighbors k S f) = neighbors k S (leftDiff k a f) := by
  funext x
  change (∑ d ∈ S, f (a*x*d)) - (∑ d ∈ S, f (x*d)) = ∑ d ∈ S, (f (a*(x*d)) - f (x*d))
  simp only [Finset.sum_sub_distrib,mul_assoc]

theorem leftDiff_project (sgn : Sign e Γ ε) (t : T) (s : Bool) (f : A → k) :
    project k ε s (leftDiff k (e t) f) = leftDiff k (e t) (project k ε s f) := by
  funext x
  change (if ε x = s then f (e t*x) - f x else 0) =
    (if ε (e t*x) = s then f (e t*x) else 0) - (if ε x = s then f x else 0)
  rw [sgn.mul,sgn.normOne,Bool.false_xor]
  split <;> simp

theorem fixed_of_leftDiff [Group.IsPerfect G]
    (normal : ∀ a : A, ∀ t, ∃ t', e t' * a = a * e t) (f : A → k)
    (fixed : ∀ t g, action k (e.comp i) g (leftDiff k (e t) f) = leftDiff k (e t) f)
    (g : G) : action k (e.comp i) g f = f := by
  funext x
  let d : G →* Multiplicative k := {
    toFun h := .ofAdd (f (x*e (i h)) - f x)
    map_one' := by simp
    map_mul' := by
      intro a b
      obtain ⟨t,ht⟩ := normal x (i a)
      have hb : f (e t*(x*e (i b))) - f (x*e (i b)) = f (e t*x) - f x :=
        congrFun (fixed t b) x
      rw [← mul_assoc,ht] at hb
      change Multiplicative.ofAdd (f (x*e (i (a*b))) - f x) =
        Multiplicative.ofAdd ((f (x*e (i a)) - f x) + (f (x*e (i b)) - f x))
      rw [map_mul,map_mul,← mul_assoc,← hb]
      congr 1
      abel }
  have h : d g = 1 := Abelianization.commutator_subset_ker d Group.IsPerfect.mem_commutator
  exact sub_eq_zero.mp (congrArg Multiplicative.toAdd h)

variable {P Y Q : Type} [Field P] [TopologicalSpace P] [AddCommGroup Y] [Module k Y]
    {ω : Bool → G →* Y ≃ₗ[k] Y} [Group.IsPerfect G] [IsSimpleGroup (G ⧸ Subgroup.center G)]

theorem compared_mod_norm (pair : Marks.Pair P ω)
    (normal : ∀ a : A, ∀ t, ∃ t', e t' * a = a * e t)
    (sgn : Sign e Γ ε) (S : Q → Finset A) (sign : Q → Bool)
    (away : ∀ q g, ∀ d ∈ S q, d*e (i g) = e (i g)*d)
    (moves : ∀ q, ∀ d ∈ S q, ε d = sign q)
    (x : A → k) (marks : ∀ s, Marks.ComesFrom (action k (e.comp i)) (ω s) (project k ε s x))
    (dup : ∀ q, ∃ q', sign q' = !(sign q) ∧ ∀ t,
      leftDiff k (e t) (neighbors k (S q') x) = leftDiff k (e t) (neighbors k (S q) x)) :
    ∀ q g, action k (e.comp i) g (neighbors k (S q) x) = neighbors k (S q) x := by
  intro q
  apply fixed_of_leftDiff normal
  intro t g
  rw [leftDiff_sum]
  refine Marks.compared_fixed pair (action k (e.comp i)) (leftDiff k (e t) x)
    (fun r => neighbors k (S r)) (project k ε) (project_sum ε) ?_
    (fun r h => commute (away r h)) sign (fun r s => move_sign sgn (moves r) s _) ?_ q g
  · intro s
    rw [leftDiff_project sgn]
    exact Marks.from_map _ (marks s) _ (fun h => leftDiff_commute _ _)
  intro r
  obtain ⟨s,h,eq⟩ := dup r
  exact ⟨s,h,by simpa only [leftDiff_sum] using eq t⟩

end
end ACSP.ClassSet
