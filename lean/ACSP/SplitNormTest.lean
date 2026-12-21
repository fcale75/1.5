import ACSP.SplitNormLift

/-! # The test on two cosets without reciprocity for norm characters -/
namespace ACSP.ClassSet
open DoubleCoset Hecke OddDivision Module
noncomputable section
variable {A T K k I Q : Type} [Group A] [Group T]
    [NormedField K] [IsUltrametricDist K] [CharZero K]
    [Field k] [CharP k 2] {Γ U : Subgroup A}
    {e : T →* A} {P : GaloisFamily K I Q} {S : Q → Finset A}
local notation "C" => Classes Γ U
local notation "R" => order K
local notation "ι" => algebraMap (order K) K

variable [Fintype I] {N : Type} [Group N] [TopologicalSpace N]

omit [CharZero K] in
theorem Expansion.compare {B : I → Classes Γ U → K} {w : Classes Γ U → R} {a : I → K}
    (exp : Expansion (Γ := Γ) (U := U) e B w a)
    (normal : ∀ z : A, ∀ t, ∃ t', e t' * z = z * e t)
    (j : N → A) (u : T)
    (depth : ∀ i, a i ≠ 0 → comparison Γ U j (e u) K (B i) ∈ differences N K) :
    comparison Γ U j (e u) K (coefficients ι w) ∈ differences N K := by
  have eq : comparison Γ U j (e u) K (coefficients ι w) =
      ∑ i, a i • comparison Γ U j (e u) K (B i) := by
    funext x
    obtain ⟨t,ht⟩ := normal (j x) u
    have h := congrFun (exp t) (j x)
    rw [Finset.sum_apply] at h ⊢
    have aux (f : C → K) : comparison Γ U j (e u) K f x = classDiff Γ U K (e t) f (j x) := by
      change f (mk Γ U (j x * e u)) - f (mk Γ U (j x)) =
        f (mk Γ U (e t * j x)) - f (mk Γ U (j x))
      rw [ht]
    simpa only [Pi.smul_apply,aux] using h
  rw [eq]
  apply Submodule.sum_mem
  intro i _
  by_cases z : a i = 0
  · rw [z,zero_smul]
    exact Submodule.zero_mem _
  exact Submodule.smul_mem _ _ (depth i z)

variable [IsTopologicalGroup N] [CompactSpace N] [TotallyDisconnectedSpace N]

theorem EigenModNorm.split_test (σ : R →+* k) (rep : ∀ q, Representatives U (S q))
    (B : Basis I K (C → K)) (eig : EigenModNorm (Γ := Γ) (U := U) e P S B)
    (normal : ∀ z : A, ∀ t, ∃ t', e t' * z = z * e t) (j : N → A) (u : T)
    (orders : ∀ H : OpenNormalSubgroup N, (Nat.card (N ⧸ H.toOpenSubgroup.toSubgroup) : k) ≠ 0)
    (depth : ∀ i, P.Scalar i → comparison Γ U j (e u) K (B i) ∈ differences N K)
    (away : ∀ q, ∀ d ∈ S q, d*e u = e u*d)
    (v : C → R)
    (fixed : ∀ q, right k (e u) (neighbors k (S q) (reduce σ Γ U v)) =
      neighbors k (S q) (reduce σ Γ U v))
    (c : k) (same : ∀ x, reduce σ Γ U v (j x * e u) - reduce σ Γ U v (j x) = c) :
    c = 0 := by
  have _ := fraction K
  let δ : (A → k) →ₗ[k] A → k := (right k (e u)).toLinearMap - LinearMap.id
  have app (z : A → k) : δ z = right k (e u) z - z := rfl
  have comm (q : Q) (z : A → k) : neighbors k (S q) (δ z) = δ (neighbors k (S q) z) := by
    rw [app,app,map_sub,commute (away q)]
  obtain ⟨w,b,a,nb,eq,exp,supp⟩ := eig.filter σ rep B δ comm v
    (fun q => by rw [app,fixed,sub_self])
  have mem := exp.compare normal j u (fun i nz =>
    depth i (Classical.byContradiction fun h => nz (supp i h)))
  have constant (x : N) :
      σ (w (mk Γ U (j x * e u))) - σ (w (mk Γ U (j x))) = b * c := by
    rw [← same x]
    exact congrFun eq (j x)
  have h := no_constant_difference _ _ σ (algebraMap (order K) K)
    (IsFractionRing.injective _ _) orders w (b*c) constant mem
  exact (mul_eq_zero.mp h).resolve_left nb

end
end ACSP.ClassSet
