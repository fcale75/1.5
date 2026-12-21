import ACSP.CosetDifference
import ACSP.ClassSystems

/-!
# The split-place Hecke test

It suffices to compare values on a compact subgroup and one coset.
Only the difference after reduction is taken. In particular the
coset representative need not normalize the level of the lift.
-/
namespace ACSP.ClassSet
open Hecke Module DoubleCoset OddDivision
noncomputable section
variable {N : Type} [Group N] [TopologicalSpace N] [IsTopologicalGroup N]
    [CompactSpace N] [TotallyDisconnectedSpace N]
    {K k A Q I : Type} [NormedField K] [IsUltrametricDist K] [CharZero K]
    [Group A] [Field k] [CharP k 2] [Finite I]
    {Γ U : Subgroup A} (P : GaloisFamily K I Q) (σ : order K →+* k)
    (S : Q → Finset A) (reps : ∀ q, Representatives U (S q))
    (B : Basis I K (Classes Γ U → K))
    (eigen : ∀ i q, hecke K Γ U (S q) (B i) = (P.eig i q).val • B i)

def comparison (Γ U : Subgroup A) (j : N → A) (u : A) (K : Type) [Field K] :
    (Classes Γ U → K) →ₗ[K] N → K :=
  compareCosets K (fun x => mk Γ U (j x * u)) (fun x => mk Γ U (j x))

include reps eigen in
theorem split_test (j : N → A) (u : A)
    (orders : ∀ H : OpenNormalSubgroup N, (Nat.card (N ⧸ H.toOpenSubgroup.toSubgroup) : k) ≠ 0)
    (depth : ∀ i, P.Scalar i → comparison Γ U j u K (B i) ∈ differences N K)
    (away : ∀ q, ∀ d ∈ S q, d*u = u*d)
    (v : Classes Γ U → order K)
    (neighbors_fixed : ∀ q, right k u (neighbors k (S q) (reduce σ Γ U v)) =
      neighbors k (S q) (reduce σ Γ U v))
    (c : k) (same : ∀ x, reduce σ Γ U v (j x * u) - reduce σ Γ U v (j x) = c) :
    c = 0 := by
  let _ := Fintype.ofFinite I
  have _ := fraction K
  let D := systems P σ S reps B eigen
  let δ : (A → k) →ₗ[k] A → k := (right k u).toLinearMap - LinearMap.id
  have app (z : A → k) : δ z = right k u z - z := rfl
  have comm (q : Q) (z : A → k) : neighbors k (S q) (δ z) = δ (neighbors k (S q) z) := by
    rw [app,app,map_sub,commute (away q)]
  obtain ⟨w,b,nb,eq,supp⟩ := D.scalar_lift δ comm v
    (fun q => by rw [app,neighbors_fixed,sub_self])
  have mem : comparison Γ U j u K (coefficients (algebraMap (order K) K) w) ∈ differences N K := by
    apply compare_basis _ _ B
    intro i nz
    exact depth i (Classical.byContradiction fun h => nz (supp i h))
  have constant (x : N) :
      σ (w (mk Γ U (j x * u))) - σ (w (mk Γ U (j x))) = b * c := by
    rw [← same x]
    exact congrFun eq (j x)
  have h := no_constant_difference _ _ σ (algebraMap (order K) K)
    (IsFractionRing.injective _ _) orders w (b*c) constant mem
  exact (mul_eq_zero.mp h).resolve_left nb

end
end ACSP.ClassSet
