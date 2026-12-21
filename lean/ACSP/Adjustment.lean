import ACSP.DetectionOpen
import Mathlib.Topology.Algebra.ClopenNhdofOne

/-!
# Lemma 4.2 with a single prescribed exponent

Fix a compact open subgroup K downstairs. The detecting neighborhoods
and M are chosen before the subgroup H is chosen. A local M-th root
whose image lies in K gives a correction small enough upstairs.
-/
namespace ACSP.Detection
open Kernel Topology
open scoped commutatorElement

variable {E A k : Type*} [Group E] [Group A] [TopologicalSpace E]
    [TopologicalSpace A] [Field k] {p : E →* A}

def Test (f : V p.ker k) (K : Subgroup A) (U : Set A) (Z : Set E) (m : ℕ) : Prop :=
  ∀ u w a : E, p u ∈ U → p w ∈ K → a ∈ Z →
    ∀ h : ⁅u,(w^m)⁻¹*a⁆ ∈ p.ker, f.val ⟨⁅u,(w^m)⁻¹*a⁆,h⟩ ≠ 0

section Uniform
variable [IsTopologicalGroup E] [TotallyDisconnectedSpace E]

theorem small_powers (proper : IsProperMap p) (K : Subgroup A) (cp : IsCompact (K : Set A))
    {B : Set E} (near : B ∈ 𝓝 (1 : E)) :
    ∃ m : ℕ, 0 < m ∧ ∀ x : E, p x ∈ K → x^m ∈ B := by
  let P := K.comap p
  have : CompactSpace P := isCompact_iff_compactSpace.mp (proper.isCompact_preimage cp)
  obtain ⟨W,sub,op,one⟩ := mem_nhds_iff.mp near
  obtain ⟨N,hn⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (op.preimage (continuous_subtype_val : Continuous (fun x : P => x.val)))
    (show (1 : P) ∈ Subtype.val ⁻¹' W from one)
  let M := N.toOpenSubgroup.toSubgroup
  have : M.Normal := N.isNormal'
  have : Finite (P ⧸ M) := M.quotient_finite_of_isOpen N.toOpenSubgroup.isOpen
  refine ⟨Nat.card (P ⧸ M),Nat.card_pos,fun x hx => ?_⟩
  let y : P := ⟨x,hx⟩
  have mem : y ^ Nat.card (P ⧸ M) ∈ M := by
    apply (QuotientGroup.eq_one_iff _).mp
    change QuotientGroup.mk' M _ = 1
    rw [map_pow]
    exact pow_card_eq_one'
  exact sub (hn mem)

theorem obtain_test (proper : IsProperMap p) (K : Subgroup A) (cp : IsCompact (K : Set A))
    (f : V p.ker k) (t : E) (z : p.ker) (ne : f.val (conjugate t z) ≠ f.val z) :
    ∃ U ∈ 𝓝 (p t), ∃ Z ∈ 𝓝 z.val, ∃ m : ℕ, 0 < m ∧ Test f K U Z m := by
  obtain ⟨U,hU,B,hB,Z,hZ,good⟩ := neighborhoods proper f t z ne
  obtain ⟨m,hm,small⟩ := small_powers proper K cp hB
  exact ⟨U,hU,Z,hZ,m,hm,fun u w a hu hw ha => good u _ a hu (small w hw) ha⟩

end Uniform

variable {F B D L : Type*} [Group F] [TopologicalSpace F] [Group B] [Group D] [Group L]
    {q : F →* B} {φ : F →* E}

/-- Restriction along the map of arithmetic completions, allowing a
homomorphism of the smaller group with a nontrivial kernel. -/
def restriction (f : V p.ker k) (cont : Continuous φ) (maps : q.ker ≤ (p.comp φ).ker) :
    V q.ker k :=
  let r := (φ.comp q.ker.subtype).codRestrict p.ker (fun x => maps x.property)
  ⟨f.val ∘ r,fun x y => by simp only [Function.comp_apply,map_mul,f.property.1],
    f.property.2.comp_continuous ((cont.comp continuous_subtype_val).subtype_mk _)⟩

omit [TopologicalSpace A] in
/-- Apply the neighborhoods of the preceding theorem. Here r projects the
local lifts D onto L, u lifts the torus element and w lifts the root.
The corrected element has trivial local component, which is expressed
by the commutation hypothesis. -/
theorem restriction_noninvariant [Group.IsPerfect L] {f : V p.ker k}
    {K : Subgroup A} {U : Set A} {Z : Set E} {m : ℕ} (test : Test f K U Z m)
    (cont : Continuous φ) (maps : q.ker ≤ (p.comp φ).ker)
    (j : D →* F) (r : D →* L) (surj : Function.Surjective r)
    (ker : ∀ v, r v = 1 → q (j v) = 1)
    (u w : D) (a : F)
    (hu : p (φ (j u)) ∈ U) (hw : p (φ (j w)) ∈ K) (ha : φ a ∈ Z)
    (comm : ∀ v : D, Commute (q (j v)) (q (((j w)^m)⁻¹*a))) :
    ¬ invariant (restriction f cont maps) := by
  intro inv
  let b := ((j w)^m)⁻¹*a
  let d : q.ker := defect j b comm u
  have zero := kills_local (restriction f cont maps) inv j b comm r surj ker u
  have eq : φ d.val = ⁅φ (j u),(φ (j w)^m)⁻¹ * φ a⁆ := by
    change φ ⁅j u,((j w)^m)⁻¹*a⁆ = _
    rw [map_commutatorElement,map_mul,map_inv,map_pow]
  let x : p.ker := ⟨φ d.val,maps d.property⟩
  have h : ⁅φ (j u),(φ (j w)^m)⁻¹ * φ a⁆ ∈ p.ker := eq ▸ x.property
  apply test _ _ _ hu hw ha h
  rw [← show x = ⟨⁅φ (j u),(φ (j w)^m)⁻¹ * φ a⁆,h⟩ from Subtype.ext eq]
  exact zero

end ACSP.Detection
