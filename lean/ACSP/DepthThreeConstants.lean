import ACSP.DepthDecrease
import ACSP.ResidueDatum

/-! # Three constants for a smooth representation detected by Weil coordinates

Induct on the dimension at depth two. A nontrivial action gives a
quotient whose contribution there is positive. No prior finiteness
of the number of coordinates or composition factors is necessary.
-/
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

include A i in
omit [CharP k 2] [DecidableEq I] in
theorem residue_bound : 3 ≤ (Q₀) := by
  have := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  have := Finite.of_equiv _ (LocalHamilton.residueEquiv v).toEquiv
  let _ := Fintype.ofFinite (ResidueField (R))
  obtain ⟨r,cp,n,pr,card⟩ := FiniteField.card' (ResidueField (R))
  have ne : r ≠ 2 := by
    rw [← ringChar.eq (ResidueField (R)) r]
    exact Gauss.Reduction.odd (O := (R).toSubring) (residue (R)) A
  have low := pr.two_le
  have val : 3 ≤ Ideal.absNorm v.asIdeal := by
    rw [← LocalHamilton.residue_card v,Nat.card_eq_fintype_card,card]
    exact le_trans (show 3 ≤ r by omega) (Nat.le_self_pow n.prop.ne' _)
  exact le_trans val (Nat.le_self_pow (Fintype.card_pos_iff.mpr ⟨i⟩).ne' _)

include p avg fin vis

theorem counts_below (n : ℕ) (st : Stable ρ U) (lt : heights v ρ U π 2 < n) :
    Counts (Q₀) (heights v ρ U π) := by
  induction n generalizing U with
  | zero => omega
  | succ n ih =>
    by_cases triv : ∀ x ∈ U, ∀ g, ρ g x = x
    · apply Counts.trivial (finrank k U)
      intro j _
      have le : U ≤ fixedSpace (R).toSubring (π.val^j) ρ :=
        fun x hx g _ => triv x hx g
      rw [heights,inf_eq_left.mpr le]
    obtain ⟨x,bad⟩ := not_forall.mp triv
    obtain ⟨mem,move⟩ := not_imp.mp bad
    obtain ⟨L,stable,piece⟩ := remove_one v A i p ρ U avg fin vis st mem move
    rcases piece with line | ⟨d,w⟩
    · have a := line 2 (by decide)
      exact (ih L stable (by omega)).line line
    have a := w 2 (by decide)
    have pos := weight_positive (residue_bound v A i) d
    exact (ih L stable (by omega)).piece d w

theorem three_constants :
    ∃ (a : ℕ) (b : ℕ → ℕ), ∀ j : ℕ, 0 < j →
      finrank k (fixedSpace (R).toSubring (π.val^j) ρ) =
        a + ((Q₀)^j-1)/2*b (j%2) + ((Q₀)^(j-1)-1)/2*b ((j-1)%2) := by
  have e := counts_below v A i p ρ ⊤ avg fin vis _ (fun _ _ _ => Submodule.mem_top)
    (Nat.lt_succ_self _)
  obtain ⟨a,b,eq⟩ := e.formula
  refine ⟨a,b,fun j hj => ?_⟩
  have r := eq j hj
  rw [heights,top_inf_eq] at r
  exact r

end
end ACSP.Sp.Parameter.Depth
