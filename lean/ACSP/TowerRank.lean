import ACSP.PicardTower

/-!
# From the tower to the rank exclusion on the quaternionic group

The unitary exclusion is proved from the component map, the local
group data and spectral inputs. It is needed only at odd depths.
-/
namespace ACSP.Sp.Factors
open Matrix Picard Kernel Depth Detection Shear Frequency Filter Topology
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous

variable {P k G : Type*} {I : Type} [Field P] [Field k] [Group G] [Fintype I]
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

variable [IsAlgClosed k] [∀ s, IsTopologicalGroup (B s)]
    [∀ s, TotallyDisconnectedSpace (R s)] [∀ s, TotallyDisconnectedSpace (B s)]
    {t : ℕ} [Fact t.Prime] [NeZero (2 : ZMod t)] {ψ₀ : ZMod t → kˣ} {r : O →+* ZMod t}

theorem from_tower (F : Factors P G I)
    (onto : Function.Surjective p) (op : IsOpenMap p)
    (onto' : ∀ s, Function.Surjective (q s)) (op' : ∀ s, IsOpenMap (q s))
    (cont : ∀ s, Continuous (φ s)) (square : ∀ s a, p (φ s a) = η s (q s a))
    (proper : ∀ s, IsProperMap (q s))
    (H : Conductor (t:O) r ψ ψ₀) (val : ∀ z : P, z ∈ O ∨ z⁻¹ ∈ O)
    (ht : (t:P) ≠ 0) (tk : (t:k) ≠ 0)
    (lim : Tendsto (fun n : ℕ => (t:P)^n) atTop (𝓝 0))
    (D : ∀ n, Level O I t n (L n))
    (bases : ∀ s n, (L n →* B s) → Prop)
    (detect : ∀ x : X E p.ker k, x ≠ 0 → ∀ U : Set G, IsOpen U → 1 ∈ U →
      ∀ n A, (∀ i, IsUnit (A i)) → ∃ s, ∃ (j : L n →* B s) (b : G), b ∈ U ∧
        Continuous j ∧ bases s n j ∧ (∀ h, η s (j h) = b * (D n).embed F A h * b⁻¹) ∧
        restrictX k (cont s) (square s) x ≠ 0)
    (full : ∀ a, FullSL (D (2*a)))
    (tower : ∀ s a (j : L (2*a) →* B s), bases s (2*a) j →
      Nonempty (Tower k (q s) j (D (2*a)) ht r)) :
    Exclusion (adelic k onto (ker_inner p))
      (F.coordinates H.add (integral_units O t lim)) := by
  apply F.unitary onto op onto' op' cont square H.add H.trivial H.smooth t ht tk lim D
    (fun s n j => Continuous j ∧ bases s n j)
  · intro x nx U hu one n A units
    obtain ⟨s,j,b,mem,cj,bj,act,ne⟩ := detect x nx U hu one n A units
    exact ⟨s,j,b,mem,cj,⟨cj,bj⟩,act,ne⟩
  rintro s n ⟨a,ha⟩
  have e : n = 2*a := by omega
  subst n
  rintro j ⟨ct,base⟩ v eig
  obtain ⟨T⟩ := tower s a j base
  exact T.exclude H val (full a) tk lim (onto' s) (proper s) (op' s) ct v eig

end ACSP.Sp.Factors
