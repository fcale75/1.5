import ACSP.DepthTwist
import ACSP.DepthPairedCounts

/-! # A similitude of odd valuation interchanges the two multiplicities -/
namespace ACSP.Sp.Parameter.Depth
open NumberField IsDedekindDomain HeightOneSpectrum IsLocalRing
open Filter Topology Module
noncomputable section
attribute [local instance] Hermitian.PrimeTopology.field Hermitian.PrimeTopology.charZero
  FiniteIdeles.proper
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
local notation "K" => v.adicCompletion F
local notation "R" => v.adicCompletionIntegers F
variable {I : Type} [Fintype I] [DecidableEq I] {k : Type} [Field k] [CharP k 2]
    {ψ : v.adicCompletion F → kˣ} (A : Base (v.adicCompletionIntegers F).toSubring ψ)
    (i : I) {c π : (v.adicCompletion F)ˣ}
    (p : Valued.v π.val = WithZero.exp (-1 : ℤ))
open Weil
variable {V : Type} [AddCommGroup V] [Module k V]
    (ρ : GroupSp I (v.adicCompletion F) →* V ≃ₗ[k] V)
    (U : Submodule k V)
local notation "Q₀" => Ideal.absNorm v.asIdeal ^ Fintype.card I
variable (avg : Average (v.adicCompletionIntegers F).toSubring π ρ)
    (fin : ∀ j : ℕ, 0 < j →
      FiniteDimensional k (fixedSpace (v.adicCompletionIntegers F).toSubring (π.val^j) ρ))
    (vis : Visible v A i ρ)
variable {s : (v.adicCompletion F)ˣ} {t : ℤ} (val : Valued.v s.val = WithZero.exp (-t))
    (odd : t % 2 = 1)
local notation "σ" => MonoidHom.comp ρ (MulEquiv.toMonoidHom (change s))
variable (av : Average (v.adicCompletionIntegers F).toSubring π (ρ.comp (change s).toMonoidHom))
    (fi : ∀ j : ℕ, 0 < j → FiniteDimensional k
      (fixedSpace (v.adicCompletionIntegers F).toSubring (π.val^j) (ρ.comp (change s).toMonoidHom)))

include p avg fin vis val odd av fi in
theorem paired_below (n : ℕ) (st : Stable ρ U) (lt : heights v ρ U π 2 < n) :
    Paired (Q₀) (heights v ρ U π) (heights v (σ) U π) := by
  induction n generalizing U with
  | zero => omega
  | succ n ih =>
    by_cases triv : ∀ x ∈ U, ∀ g, ρ g x = x
    · refine ⟨finrank k U,0,0,fun j _ => ?_⟩
      have le : U ≤ fixedSpace (R).toSubring (π.val^j) ρ :=
        fun x hx g _ => triv x hx g
      have le' : U ≤ fixedSpace (R).toSubring (π.val^j) (σ) :=
        fun x hx g _ => triv x hx (change s g)
      unfold heights
      rw [inf_eq_left.mpr le,inf_eq_left.mpr le']
      simp
    obtain ⟨x,bad⟩ := not_forall.mp triv
    obtain ⟨mem,move⟩ := not_imp.mp bad
    obtain ⟨L,stable,piece⟩ := remove_pair v A i p ρ U avg fin vis val av fi st mem move
    rcases piece with line | ⟨d,w⟩
    · have a := (line 2 (by decide)).1
      exact (ih L stable (by omega)).line line
    have a := (w 2 (by decide)).1
    have pos := weight_positive (residue_bound v A i) d
    exact (ih L stable (by omega)).piece (d := d) odd w

variable (E : V ≃ₗ[k] V)
    (tw : ∀ g x, E (ρ g x) = ρ (change s g) (E x))
    (sm : ∀ x, IsLocallyConstant (fun g => ρ g x))

include tw in
def twist_fixed (j : ℕ) : fixedSpace (R).toSubring (π.val^j) ρ ≃ₗ[k]
    fixedSpace (R).toSubring (π.val^j) (σ) where
  toFun x := ⟨E x.val,fun g h => (tw g x.val).symm.trans (congrArg E (x.property g h))⟩
  invFun x := ⟨E.symm x.val,fun g h => E.injective (by
    rw [tw,E.apply_symm_apply]
    exact x.property g h)⟩
  left_inv x := Subtype.ext (E.symm_apply_apply x.val)
  right_inv x := Subtype.ext (E.apply_symm_apply x.val)
  map_add' x y := Subtype.ext (map_add E x.val y.val)
  map_smul' a x := Subtype.ext (map_smul E a x.val)

include p fin vis val odd tw sm in
theorem equal_tower :
    ∃ a b : ℕ, ∀ j : ℕ, 0 < j →
      finrank k (fixedSpace (R).toSubring (π.val^j) ρ) =
        a + (((Q₀)^j-1)/2 + ((Q₀)^(j-1)-1)/2)*b := by
  have sm' (x : V) : IsLocallyConstant (fun g => (σ) g x) :=
    (sm x).comp_continuous (continuous_change s)
  have iso := twist_fixed v (π := π) ρ E tw
  have ft (j : ℕ) (hj : 0 < j) :
      FiniteDimensional k (fixedSpace (R).toSubring (π.val^j) (σ)) := by
    have := fin j hj
    exact Module.Finite.of_surjective (iso j).toLinearMap (iso j).surjective
  have h := paired_below v A i p ρ ⊤ (local_average v A p ρ sm) fin vis val odd
    (local_average v A p (σ) sm') ft _ (fun _ _ _ => Submodule.mem_top) (Nat.lt_succ_self _)
  have same : heights v ρ ⊤ π 1 = heights v (σ) ⊤ π 1 := by
    unfold heights
    rw [top_inf_eq,top_inf_eq]
    exact (iso 1).finrank_eq
  obtain ⟨a,b,e⟩ := h.equal (residue_bound v A i) same
  refine ⟨a,b,fun j hj => ?_⟩
  have q := e j hj
  rw [heights,top_inf_eq] at q
  exact q

end
end ACSP.Sp.Parameter.Depth
