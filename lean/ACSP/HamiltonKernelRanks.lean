import ACSP.ThetaKernelDegree
import ACSP.HamiltonTateRanks

/-! # The dimension bound at every odd level from the index theorem and Riemann–Roch -/
namespace ACSP.Arithmetic.HamiltonSplit
open Inversion HamiltonCurve Module
noncomputable section


variable {F I J k X Z R : Type} [Field F] [NumberField F] [Field k] [CharP k 2] [IsAlgClosed k]
    [Fintype I] [Fintype J] [AddCommGroup X] [AddCommGroup Z] [Module k Z]
    [CommRing R] [Algebra k R] {B : TatePower F I k (I × J)}
    {T : TateLevels F I k Z X} {ι : (R →ₐ[k] k) ↪ X}

def TateLevels.RiemannRoch (T : TateLevels F I k Z X) (ι : (R →ₐ[k] k) ↪ X) : Prop :=
  ∀ j : OddIndex, FiniteDimensional k (T.level j).space ∧
    KernelDegree ι (j.n ^ 2) (finrank k (T.level j).space)

theorem TateLevels.RiemannRoch.ranks (h : T.RiemannRoch ι)
    (b : Basis J ℚ F) (q : TateQuotient B X) (c : ℕ)
    (killed : ∀ x, (2 ^ c : ℕ) • ι x = 0)
    {L : Type} [Fintype L] [Nonempty L] (e : Basis L k (T.level 1).space)
    (rr : finrank k (T.level 1).space ^ 2 = finrank k R) : T.Ranks := by
  have pos : 0 < finrank k R := by
    rw [← rr,finrank_eq_card_basis e]
    exact pow_pos Fintype.card_pos _
  have : FiniteDimensional k R := Module.finite_of_finrank_pos pos
  have : Nontrivial R := (Module.finrank_pos_iff_of_free k R).mp pos
  refine ⟨fun j => (h j).1,fun j => ?_⟩
  have card := q.torsion_size (show Odd (j.n ^ 2) from j.odd.pow)
  have : Finite {x : X // j.n ^ 2 • x = 0} :=
    Nat.finite_of_card_ne_zero (card.trans_ne (pow_ne_zero _ (pow_ne_zero _ j.nz)))
  have bound := (h j).2.bound j.odd.pow (fun f => q.isogeny.no_two_power c _ (killed f))
  rw [card,← rr,Fintype.card_prod, mul_comm (Fintype.card I),← finrank_eq_card_basis b,
    ← pow_mul,mul_comm 2 (2 * _),pow_mul] at bound
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rwa [mul_pow]

end
end ACSP.Arithmetic.HamiltonSplit
