import ACSP.RankBound
import ACSP.Transfer

/-!
# From Lemma 4.4 and detection on unitary groups to the Levi exclusion

The compact group L n is the product at depth n+1. Matrices Y h i
describe its elements in the chosen bases. The embeddings of L n in
the smaller adelic groups are allowed to depend on the basis. We use
Lemma 4.4 only for embeddings in the prescribed family.
-/
namespace ACSP.Shear
open Kernel Detection Frequency
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous

variable {P G I k : Type*} [Field P] [Group G] [Field k] {ψ : P → kˣ}

theorem product_action {W : Type*} [AddCommGroup W] [Module k W]
    (ρ : G →* W ≃ₗ[k] W) (x : W) (j : I → G) (a : I → P)
    (add : ∀ s t, ψ (s+t) = ψ s * ψ t)
    (each : ∀ i, ρ (j i) x = (ψ (a i) : k) • x) (l : List I) :
    ρ (l.map j).prod x = (ψ (l.map a).sum : k) • x := by
  induction l with
  | nil =>
    have h := add 0 0
    rw [zero_add] at h
    have e := (mul_left_cancel ((mul_one (ψ 0)).trans h)).symm
    simp [e]
  | cons i l ih =>
    rw [List.map_cons,List.prod_cons,map_mul,LinearEquiv.mul_apply,ih,map_smul,each,
      List.map_cons,List.sum_cons,add,Units.val_mul,mul_smul,smul_comm]

variable [Fintype I] [TopologicalSpace G]
    {t : P} {K : Set (Mat P)} {F : Places k G I}
    {E J : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    {p : E →* G} [CompactSpace p.ker]
    {R B : J → Type*} [∀ s, Group (R s)] [∀ s, Group (B s)]
    [∀ s, TopologicalSpace (R s)] [∀ s, IsTopologicalGroup (R s)]
    [∀ s, TopologicalSpace (B s)] {q : ∀ s, R s →* B s} [∀ s, CompactSpace (q s).ker]
    {φ : ∀ s, R s →* E} {η : ∀ s, B s →* G}
    {L : ℕ → Type} [∀ n, Group (L n)] [∀ n, TopologicalSpace (L n)]
    [∀ n, IsTopologicalGroup (L n)] [∀ n, CompactSpace (L n)]
    [∀ n, TotallyDisconnectedSpace (L n)]

theorem via_unitary (A : Coordinates F t K ψ)
    (onto : Function.Surjective p) (op : IsOpenMap p)
    (onto' : ∀ s, Function.Surjective (q s)) (op' : ∀ s, IsOpenMap (q s))
    (cont : ∀ s, Continuous (φ s)) (square : ∀ s a, p (φ s a) = η s (q s a))
    (add : ∀ a b, ψ (a+b) = ψ a * ψ b)
    (Y : ∀ n, L n → I → Mat P) (integral : ∀ n h i, Y n h i ∈ K)
    (ι : ∀ n, (I → Mat P) → L n →* G)
    (product : ∀ n U, (∀ i, IsUnit (U i)) → ∀ h, ι n U h =
      (Finset.univ.toList.map (fun i => (A.levi i (U i) (g t n (Y n h i))).val)).prod)
    (χ : ∀ n, L n →* kˣ) (lc : ∀ n, IsLocallyConstant (χ n))
    (formula : ∀ n h, χ n h = ψ (∑ i, (Y n h i 0 0 - Y n h i 1 1)/t))
    (orders : ∀ n, ∀ N : OpenNormalSubgroup (L n),
      (Nat.card (L n ⧸ N.toOpenSubgroup.toSubgroup) : k) ≠ 0)
    (bases : ∀ s n, (L n →* B s) → Prop)
    (detect : ∀ x : X E p.ker k, x ≠ 0 → ∀ O : Set G, IsOpen O → 1 ∈ O →
      ∀ n U, (∀ i, IsUnit (U i)) → ∃ s, ∃ (j : L n →* B s) (b : G), b ∈ O ∧
        Continuous j ∧ bases s n j ∧ (∀ h, η s (j h) = b * ι n U h * b⁻¹) ∧
        restrictX k (cont s) (square s) x ≠ 0)
    (picard : ∀ s n, Odd (n+1) → ∀ j, bases s n j → ∀ v : V (q s).ker k,
      Eigen ((adelicV k (onto' s) (ker_inner (q s))).comp j) (χ n) v → v = 0) :
    Exclusion (adelic k onto (ker_inner p)) A := by
  intro U unit n odd x each
  by_contra nz
  let ρ := adelic k onto (ker_inner p)
  have eig : Eigen (ρ.comp (ι n U)) (χ n) x := by
    intro h
    rw [MonoidHom.comp_apply,product n U unit,formula]
    let a := fun i => (Y n h i 0 0 - Y n h i 1 1)/t
    have pa := product_action ρ x (fun i => (A.levi i (U i) (g t n (Y n h i))).val)
      a add (fun i => each i _ (integral n h i)) Finset.univ.toList
    rw [Finset.sum_map_toList] at pa
    exact pa
  obtain ⟨s,j,b,fix,cj,basis,conj,det⟩ :=
    detect x nz _ ((smooth_adelic onto op (ker_inner p) x).isOpen_fiber x)
      (by simp) n U unit
  obtain ⟨v,nv,ev,_⟩ := transfer onto (onto' s) (op' s) (cont s) (square s) cj b
    conj (χ n) (lc n) (orders n) x fix det eig
  exact nv (picard s n odd j basis v ev)

end ACSP.Shear
