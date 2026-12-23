import ACSP.HurwitzShearKernel

/-! # Detecting a vector in a smooth rank-one representation over the local field -/
namespace ACSP.Hurwitz.LocalModel
open Sp Sp.Parameter Picard Picard.Sim Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]
local notation "P" => ℚ_[p]
local notation "O" => PadicInt.subring p
variable {c : ℚ_[p]ˣ} (R : Scale c)
variable {k : Type} [Field k] [CharP k 2] (D : OddDivision.Parameters k p)
local notation "W" => Test k (Fin 3) ℚ_[p]
local notation "X" => Fin 3 → ℚ_[p]
local notation "Z" => Fin 3 → ℤ_[p]
local notation "Y" => Fin 3 → ZMod p
open FiniteModel
variable {G V : Type} [Group G] [AddCommGroup V] [Module k V]
    (C : CentralQuotient (ZMod p) G) (ρ : G →* V ≃ₗ[k] V)
local notation "M" => Matrix (Fin 3) (Fin 3) ℤ_[p]
variable {U : Type} [AddCommGroup U] [Module k U]
    (σ : GroupSp (Fin 3) ℚ_[p] →* U ≃ₗ[k] U)

structure RankBound : Prop where
  smooth : ∀ x, IsLocallyConstant (fun g => σ g x)
  fixed : ∀ x, (∀ g, σ g x = x) → x = 0
  rank : ∀ x B, B.IsSymm → Sp.freq D.D.add σ B x → B.rank ≤ 1

theorem detect_local [IsAlgClosed k] (r : RankBound D σ) {x : U} (hx : x ≠ 0) :
    ∃ (a : ℚ_[p]ˣ) (f : U →ₗ[k] Test k (Fin 3) ℚ_[p]),
      (∀ g u, f (σ g u) = D.base.Ω a g (f u)) ∧ f x ≠ 0 := by
  let a : D.c → ℚ_[p]ˣ := fun y => Units.mk0 y.val (D.nz _ y.property)
  have tk := CharP.cast_ne_zero_of_ne_of_prime k (Fact.out : p.Prime) D.odd_prime.symm
  have rank := Sp.of_rank_bound D.D σ p tk (Picard.padic_lim p) r.smooth r.rank
  obtain ⟨m⟩ := D.base.embedding (a := a) rank r.fixed D.cover
  obtain ⟨i,hi⟩ := m.detect x hx
  exact ⟨a (m.parameter i),m.p i,m.equiv i,hi⟩

end
end ACSP.Hurwitz.LocalModel
