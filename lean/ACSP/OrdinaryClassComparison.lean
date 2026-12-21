import ACSP.ClassFixedAway

/-! # Comparing the ordinary Hecke operators on the original class set

The projections to the two signs need not have the original level.
Only their sum and its translates enter the finite class calculation.
-/
namespace ACSP.ClassSet
open DoubleCoset
noncomputable section
variable {A G T k Q Y P : Type} [Group A] [Group G] [Group T] [Field k]
    [AddCommGroup Y] [Module k Y] [Field P] [TopologicalSpace P]
    {Γ U : Subgroup A} {Δ : Subgroup T} {e : T →* A} {i : G →* T}
    {ε : A → Bool} {u : T} {ω : Bool → G →* Y ≃ₗ[k] Y}
local notation "X" => Classes Γ U → k
local notation "pull" => pullClass Γ U k
local notation "L" => translate k Γ U (e u)

theorem marked_difference (sgn : Sign e Γ ε) (apart : ∀ g, u*i g = i g*u)
    (ha : e u ∈ Subgroup.normalizer (U : Set A)) (x : X)
    (marks : ∀ s, Marks.ComesFrom (action k (e.comp i)) (ω s) (project k ε s (pull x)))
    (s : Bool) :
    Marks.ComesFrom (action k (e.comp i)) (ω s) (project k ε s (pull (L x - x))) := by
  let D := (right k (e u)).toLinearMap - LinearMap.id
  have eq : project k ε s (pull (L x - x)) = D (project k ε s (pull x)) := by
    funext z
    change (if ε z = s then L x (mk Γ U z) - x (mk Γ U z) else 0) =
      (if ε (z * e u) = s then x (mk Γ U (z * e u)) else 0) -
        (if ε z = s then x (mk Γ U z) else 0)
    rw [translate_apply ha,sgn.mul,sgn.normOne,Bool.xor_false]
    split <;> simp
  rw [eq]
  apply Marks.from_map _ (marks s)
  intro g v
  funext z
  change v (z * e u * e (i g)) - v (z * e (i g)) =
    v (z * e (i g) * e u) - v (z * e (i g))
  rw [mul_assoc,mul_assoc,← map_mul,apart,map_mul]

variable [TopologicalSpace A] [IsTopologicalGroup A] [TopologicalSpace T]
    [CharP k 2] [Group.IsPerfect G] [IsSimpleGroup (G ⧸ Subgroup.center G)]

theorem ordinary_class_fixed (pair : Marks.Pair P ω) (ap : Approximation e i Δ Γ)
    (op : IsOpen (U : Set A)) (sgn : Sign e Γ ε) (apart : ∀ g, u*i g = i g*u)
    (ha : e u ∈ Subgroup.normalizer (U : Set A)) {n : ℕ} (odd : Odd n) (hn : e u ^ n ∈ U)
    (S : Q → Finset A) (sign : Q → Bool) (rep : ∀ q, Representatives U (S q))
    (away : ∀ q, ∀ a ∈ S q, a * e u = e u * a)
    (awayP : ∀ q g, ∀ a ∈ S q, a * e (i g) = e (i g) * a)
    (same : ∀ q, ∀ a ∈ S q, ε a = sign q)
    (dup : ∀ q, ∃ z, sign z = !(sign q) ∧ ∀ v : X,
      hecke k Γ U (S z) (L v - v) = hecke k Γ U (S q) (L v - v))
    (zero : ∀ y : X, (∀ q, hecke k Γ U (S q) y = 0) → L y = y)
    (x : X) (marks : ∀ s, Marks.ComesFrom (action k (e.comp i)) (ω s) (project k ε s (pull x))) :
    L x = x := by
  let y := L x - x
  have eq (q) : pull (hecke k Γ U (S q) y) = neighbors k (S q) (pull y) :=
    funext (hecke_apply (rep q) y)
  have paired (q) : ∃ z, sign z = !(sign q) ∧
      neighbors k (S z) (pull y) = neighbors k (S q) (pull y) := by
    obtain ⟨z,hz,equal⟩ := dup q
    exact ⟨z,hz,by rw [← eq,← eq]; exact congrArg pull (equal x)⟩
  have fixed := Marks.compared_fixed pair (action k (e.comp i)) (pull y)
    (fun q => neighbors k (S q)) (project k ε) (project_sum ε)
    (marked_difference sgn apart ha x marks) (fun q g => commute (awayP q g))
    sign (fun q s => move_sign sgn (same q) s _) paired
  apply fixed_of_invariant_difference ha odd hn
  apply zero
  intro q
  have inv := class_fixed_away ap op (hecke k Γ U (S q) y)
    (fun g => by rw [eq]; exact fixed q g) u
  have h : hecke k Γ U (S q) y = L (hecke k Γ U (S q) x) - hecke k Γ U (S q) x := by
    unfold y
    rw [map_sub,commute_class (rep q) ha (away q)]
  rw [h] at inv
  exact h.trans (sub_eq_zero.mpr (fixed_of_invariant_difference ha odd hn _ inv))

end
end ACSP.ClassSet
