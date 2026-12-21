import ACSP.TowerRank
import ACSP.Varying

/-!
# The rank exclusion from the geometry of two reflections

The auxiliary place W acts trivially by conjugation on the
prescribed local factors. Conjugate the maps of completions by
a lift supported at W. The component and its tower are unchanged.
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

variable {Γ : Type*} [Group Γ] {j : Γ →* E} [TotallyDisconnectedSpace E]
    {W R₀ : Subgroup G} [W.Normal] [R₀.Normal] [Group.IsPerfect W]
    [Group.IsPerfect R₀] [IsSimpleGroup (W ⧸ Subgroup.center W)]
    {A : J → Type*} [∀ i, Group (A i)] [∀ i, Group.IsPerfect (A i)]

theorem from_geometry (F : Factors P G I)
    (onto : Function.Surjective p) (op : IsOpenMap p)
    (onto' : ∀ s, Function.Surjective (q s)) (op' : ∀ s, IsOpenMap (q s))
    (cont : ∀ s, Continuous (φ s)) (square : ∀ s a, p (φ s a) = η s (q s a))
    (proper : ∀ s, IsProperMap (q s))
    (H : Conductor (t:O) r ψ ψ₀) (val : ∀ z : P, z ∈ O ∨ z⁻¹ ∈ O)
    (ht : (t:P) ≠ 0) (tk : (t:k) ≠ 0)
    (lim : Tendsto (fun n : ℕ => (t:P)^n) atTop (𝓝 0))
    (D : ∀ n, Level O I t n (L n))
    (bases : ∀ s n, (L n →* B s) → Prop)
    (dense : DenseRange j) (properG : IsProperMap p)
    (centralW : Centrality p.ker p W) (centralR : Centrality p.ker p R₀)
    (s : E) (sW : W) (nc : sW ∉ Subgroup.center W)
    (conj : ∀ w : W, p s * w.val = (sW*w*sW⁻¹).val * p s)
    (u : E) (h : R₀) (proj : p u = h.val) (comm : Commute (p u) (p s))
    (generate : Subgroup.closure (contracted h) = ⊤)
    (K : Subgroup G) (cp : IsCompact (K : Set G))
    (v : ∀ i, Factor (A i) (B i))
    (geo : ∀ U : Set G, IsOpen U → 1 ∈ U → ∀ n Y, (∀ i, IsUnit (Y i)) →
      FamilyGeometry j p q φ η v s u K (fun i =>
        ∃ (ι : L n →* B i) (b : G), b ∈ U ∧ Continuous ι ∧ bases i n ι ∧
          (∀ l, η i (ι l) = b * (D n).embed F Y l * b⁻¹) ∧
          ∀ w ∈ W, ∀ l, Commute w (η i (ι l))))
    (full : ∀ a, FullSL (D (2*a)))
    (tower : ∀ s a (j : L (2*a) →* B s), bases s (2*a) j →
      Nonempty (Tower k (q s) j (D (2*a)) ht r)) :
    Exclusion (adelic k onto (ker_inner p))
      (F.coordinates H.add (integral_units O t lim)) := by
  let φ' : ∀ a : J × E, R a.1 →* E := fun a => Detection.transport a.2⁻¹ (φ a.1)
  let η' : ∀ a : J × E, B a.1 →* G := fun a => Detection.transport (p a.2⁻¹) (η a.1)
  have c' (a : J × E) : Continuous (φ' a) := cont_conj (cont a.1) _
  have sq' (a : J × E) (y : R a.1) : p (φ' a y) = η' a (q a.1 y) :=
    square_conj (square a.1) _ _
  apply F.from_tower (R := fun a : J × E => R a.1) (B := fun a : J × E => B a.1)
    (q := fun a => q a.1) (φ := φ') (η := η') onto op
    (fun a => onto' a.1) (fun a => op' a.1) c' sq' (fun a => proper a.1)
    H val ht tk lim D (fun a => bases a.1) _ full (fun a => tower a.1)
  intro x nx U openU one n Y units
  obtain ⟨i,⟨ι,b,hb,ct,base,act,apart⟩,a,ha,nz⟩ :=
    varying dense properG op onto centralW centralR s sW nc conj u h proj comm generate
      K cp cont square onto' v (geo U openU one n Y units) x nx
  refine ⟨(i,a),ι,b,hb,ct,base,?_,?_⟩
  · intro l
    change p a⁻¹ * η i (ι l) * (p a⁻¹)⁻¹ = _
    rw [map_inv,(apart _ ha l).inv_left.eq,mul_assoc,mul_inv_cancel,mul_one,act]
  obtain ⟨f,rfl⟩ := (invariants E p.ker k).mkQ_surjective x
  rw [restrictX_apply]
  rw [onX_apply] at nz
  change (invariants (R i) (q i).ker k).mkQ (restrictV k (cont i) (square i)
    (onV E p.ker k a f)) ≠ 0 at nz
  have e := translate (cont i) (square i) f a⁻¹
  rw [inv_inv] at e
  rw [e] at nz
  exact nz

end ACSP.Sp.Factors
