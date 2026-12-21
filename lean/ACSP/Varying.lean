import ACSP.Restriction

/-!
# Detection when the subgroup varies

For a varying unitary or quaternionic subgroup we can make the
initial translation at one auxiliary place itself. This preserves
the actions at every prescribed place. Only the later approximation
to a kernel element needs to be rational.
-/
namespace ACSP.Detection
open Kernel Topology
open scoped commutatorElement
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous

variable {Γ E A k : Type*} [Group Γ] [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [Group A] [TopologicalSpace A] [Field k] {p : E →* A} {j : Γ →* E}
    {W H : Subgroup A} [W.Normal] [H.Normal] [Group.IsPerfect W] [Group.IsPerfect H]
    [IsSimpleGroup (W ⧸ Subgroup.center W)]

omit [TopologicalSpace A] in
theorem local_move (onto : Function.Surjective p)
    (central : Centrality p.ker p W) (s : E) (sW : W) (nc : sW ∉ Subgroup.center W)
    (conj : ∀ w : W, p s * w.val = (sW*w*sW⁻¹).val * p s)
    (x : X E p.ker k) (nz : x ≠ 0) :
    ∃ b : E, p b ∈ W ∧ onX E p.ker k s (onX E p.ker k b x) ≠ onX E p.ker k b x := by
  let ρ := adelic k onto (ker_inner p)
  have compat (w : W) :
      ρ (p s) * (ρ.comp W.subtype) w = (ρ.comp W.subtype) (sW*w*sW⁻¹) * ρ (p s) := by
    change ρ (p s) * ρ w.val = ρ (sW*w*sW⁻¹).val * ρ (p s)
    rw [← map_mul,conj,map_mul]
  obtain ⟨g,ng⟩ := moved (ρ.comp W.subtype) (ρ (p s)) sW nc compat
    (no_local_fixed onto (ker_inner p) central) x nz
  obtain ⟨b,e⟩ := onto g.val
  refine ⟨b,e.symm ▸ g.property,?_⟩
  change ρ (p s) (ρ g.val x) ≠ ρ g.val x at ng
  rw [← e] at ng
  simpa only [ρ,adelic_apply] using ng

variable {J : Type*} {F B L : J → Type*}
    [∀ i, Group (F i)] [∀ i, Group (B i)] [∀ i, Group (L i)]
    [∀ i, TopologicalSpace (F i)] [∀ i, IsTopologicalGroup (F i)]
    {q : ∀ i, F i →* B i} {φ : ∀ i, F i →* E} {η : ∀ i, B i →* A}

/-- The condition on the subgroup at the prescribed places is arbitrary.
This input has no reference to a representation or a character. -/
def FamilyGeometry (j : Γ →* E) (p : E →* A) (q : ∀ i, F i →* B i)
    (φ : ∀ i, F i →* E) (η : ∀ i, B i →* A) (v : ∀ i, Factor (L i) (B i))
    (s t : E) (K : Subgroup A) (position : J → Prop) : Prop :=
  ∀ U ∈ 𝓝 (p t), ∀ m : ℕ, 0 < m → ∃ O : Set A, IsOpen O ∧ (1 : A) ∈ closure O ∧
    ∀ γ : Γ, p (j γ) ∈ O → ∃ i, position i ∧ ∃ a : F i, φ i a = ⁅j γ,s⁆ ∧
      (∃ h : L i, η i ((v i).incl h) ∈ U) ∧
      (∃ r : L i, r^m = (v i).proj (q i a) ∧ η i ((v i).incl r) ∈ K)

theorem varying [TotallyDisconnectedSpace E] [∀ i, Group.IsPerfect (L i)]
    (dense : DenseRange j) (proper : IsProperMap p)
    (op : IsOpenMap p) (onto : Function.Surjective p)
    (centralW : Centrality p.ker p W) (centralH : Centrality p.ker p H)
    (s : E) (sW : W) (nc : sW ∉ Subgroup.center W)
    (conj : ∀ w : W, p s * w.val = (sW*w*sW⁻¹).val * p s)
    (t : E) (h : H) (proj : p t = h.val) (comm : Commute (p t) (p s))
    (generate : Subgroup.closure (contracted h) = ⊤)
    (K : Subgroup A) (cp : IsCompact (K : Set A))
    (cont : ∀ i, Continuous (φ i)) (square : ∀ i a, p (φ i a) = η i (q i a))
    (smallOnto : ∀ i, Function.Surjective (q i)) (v : ∀ i, Factor (L i) (B i))
    {position : J → Prop} (geo : FamilyGeometry j p q φ η v s t K position)
    (x : X E p.ker k) (nz : x ≠ 0) :
    ∃ i, position i ∧ ∃ b : E, p b ∈ W ∧
      restrictX k (cont i) (square i) (onX E p.ker k b x) ≠ 0 := by
  obtain ⟨b,hb,move⟩ := local_move onto centralW s sW nc conj x nz
  obtain ⟨f,ef⟩ := (invariants E p.ker k).mkQ_surjective (onX E p.ker k b x)
  rw [← ef] at move
  obtain ⟨c,ne⟩ := witness f s t comm move
    (moving_torus proper op onto centralH t h proj generate)
  obtain ⟨U,hU,Z,hZ,m,hm,test⟩ := obtain_test proper K cp _ _ _ ne
  obtain ⟨O,hO,acc,span⟩ := geo U hU m hm
  obtain ⟨γ,hγ,z⟩ := approximate dense op proper.continuous s c hZ hO acc
  obtain ⟨i,pos,a,e,near,root⟩ := span γ hγ
  refine ⟨i,pos,b,hb,?_⟩
  rw [← ef,restrictX_apply]
  exact detects test (cont i) (η i) (square i) (smallOnto i) (v i) a (by rw [e]; exact z) near root

end ACSP.Detection
