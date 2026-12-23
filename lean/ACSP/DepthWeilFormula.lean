import ACSP.DepthValuation

/-! # The fixed-space formula at every positive depth for a single constituent -/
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

open IsDiscreteValuationRing LocalGroups

theorem quotient_size (n : ℕ) :
    Nat.card ((R) ⧸ maximalIdeal (R)^n) = Ideal.absNorm v.asIdeal ^ n := by
  rw [← LocalHamilton.residue_card v,← Submodule.cardQuot_apply,
    cardQuot_pow_of_prime (not_a_field (R))]
  rfl

theorem quotient_finite (n : ℕ) : Finite ((R) ⧸ maximalIdeal (R)^n) := by
  apply Nat.finite_of_card_ne_zero
  rw [quotient_size]
  exact pow_ne_zero _ (mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot)

include p in
set_option maxHeartbeats 1600000 in
theorem local_formula {d : ℤ} (a : Valued.v c.val = WithZero.exp (-d))
    {j : ℕ} (pos : 0 < j) :
    let _ : NeBot (𝓝[≠] (0 : I → K)) := Arithmetic.OddProduct.punctured i
    let U := fixedSpace (R).toSubring (π.val^j) (fullModel A i c).coreAction
    FiniteDimensional k U ∧ finrank k U =
      ((Ideal.absNorm v.asIdeal ^ Fintype.card I) ^ width j d - 1) / 2 := by
  let _ : NeBot (𝓝[≠] (0 : I → K)) := Arithmetic.OddProduct.punctured i
  let q := maximalIdeal (R) ^ width j d
  have b := scaling v p j d
  have bounds := local_bounds v p a b pos
  have : Finite ((R) ⧸ q) := quotient_finite v _
  let _ := Fintype.ofFinite ((R) ⧸ q)
  obtain ⟨r⟩ := residue_reps (O := (R).toSubring) q (period_ideal v a b pos) I
  obtain ⟨fin,eq⟩ := core_dimension A i r bounds
  refine ⟨fin,eq.trans ?_⟩
  have size : Nat.card ((R).toSubring ⧸ q) = Ideal.absNorm v.asIdeal ^ width j d := quotient_size v _
  rw [← Nat.card_eq_fintype_card,Nat.card_fun,size,Nat.card_eq_fintype_card (α := I),
    ← pow_mul,Nat.mul_comm, pow_mul]

end
end ACSP.Sp.Parameter.Depth
