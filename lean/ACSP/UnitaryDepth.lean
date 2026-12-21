import ACSP.DepthCharacter
import ACSP.UnitaryExclusion

/-!
# The simultaneous exclusion from the unitary surface

The product formula, trace character, and quotient orders in the
transfer are proved here for the depth subgroups. The inputs are
geometric detection in suitable bases and the cohomological exclusion
of Lemma 4.4 for the unitary groups themselves.
-/
namespace ACSP.Sp.Factors
open Matrix Kernel Depth Detection Shear Frequency Filter Topology
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous

variable {P k G I : Type*} [Field P] [Field k] [Group G] [Fintype I]
    [TopologicalSpace G] [TopologicalSpace P] [IsTopologicalRing P] [T2Space P]
    {ψ : P → kˣ} {O : Subring P} [CompactSpace O]
    {E J : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    {p : E →* G} [CompactSpace p.ker]
    {R B : J → Type*} [∀ s, Group (R s)] [∀ s, Group (B s)]
    [∀ s, TopologicalSpace (R s)] [∀ s, IsTopologicalGroup (R s)]
    [∀ s, TopologicalSpace (B s)] {q : ∀ s, R s →* B s} [∀ s, CompactSpace (q s).ker]
    {φ : ∀ s, R s →* E} {η : ∀ s, B s →* G}
    {L : ℕ → Type} [∀ n, Group (L n)] [∀ n, TopologicalSpace (L n)]
    [∀ n, IsTopologicalGroup (L n)] [∀ n, CompactSpace (L n)]
    [∀ n, TotallyDisconnectedSpace (L n)]

theorem unitary (F : Factors P G I)
    (onto : Function.Surjective p) (op : IsOpenMap p)
    (onto' : ∀ s, Function.Surjective (q s)) (op' : ∀ s, IsOpenMap (q s))
    (cont : ∀ s, Continuous (φ s)) (square : ∀ s a, p (φ s a) = η s (q s a))
    (add : ∀ a b, ψ (a+b) = ψ a * ψ b) (trivial : ∀ z ∈ O, ψ z = 1)
    (lc : IsLocallyConstant ψ) (t : ℕ) (ht : (t:P) ≠ 0) (tk : (t:k) ≠ 0)
    (lim : Tendsto (fun n : ℕ => (t:P)^n) atTop (𝓝 0))
    (D : ∀ n, Level O I t n (L n))
    (bases : ∀ s n, (L n →* B s) → Prop)
    (detect : ∀ x : X E p.ker k, x ≠ 0 → ∀ U : Set G, IsOpen U → 1 ∈ U →
      ∀ n A, (∀ i, IsUnit (A i)) → ∃ s, ∃ (j : L n →* B s) (b : G), b ∈ U ∧
        Continuous j ∧ bases s n j ∧ (∀ h, η s (j h) = b * (D n).embed F A h * b⁻¹) ∧
        restrictX k (cont s) (square s) x ≠ 0)
    (picard : ∀ s n, Odd (n+1) → ∀ j, bases s n j → ∀ v : V (q s).ker k,
      Eigen ((adelicV k (onto' s) (ker_inner (q s))).comp j)
        ((D n).character ht add trivial) v → v = 0) :
    Exclusion (adelic k onto (ker_inner p))
      (F.coordinates add (integral_units O t lim)) := by
  exact via_unitary _ onto op onto' op' cont square add
    (fun n => (D n).Y) (fun n => (D n).integral)
    (fun n => (D n).embed F) (fun n A _ h => (D n).embed_value F A h)
    (fun n => (D n).character ht add trivial) (fun n => (D n).character_lc ht add trivial lc)
    (fun _ _ => rfl) (fun n => (D n).orders tk lim) bases detect picard

end ACSP.Sp.Factors
