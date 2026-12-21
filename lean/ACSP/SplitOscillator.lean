import ACSP.LocalOscillator
import ACSP.WeilAtSplit

/-!
# The local classification at an odd split prime

Each coordinate corresponds to a basis vector in one multiplicity
space. The direct sum consists of finitely supported families.
No finiteness of the multiplicities is assumed.
-/
namespace ACSP.Weil.Coordinates
noncomputable section
variable {k G Y V C J : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
    [AddCommGroup Y] [Module k Y] {ρ : G →* V ≃ₗ[k] V} {ω : C → G →* Y ≃ₗ[k] Y}
    (D : Coordinates J ρ ω)

def directSum : V →ₗ[k] (J →₀ Y) where
  toFun x := Finsupp.ofSupportFinite (fun i => D.p i x) (D.finite x)
  map_add' x y := Finsupp.ext fun i => (D.p i).map_add x y
  map_smul' a x := Finsupp.ext fun i => (D.p i).map_smul a x

theorem directSum_injective : Function.Injective D.directSum := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x eq
  by_contra hx
  obtain ⟨i,hi⟩ := D.detect x hx
  exact hi (congrArg (fun f : J →₀ Y => f i) eq)

theorem directSum_equivariant (g : G) (x : V) (i : J) :
    D.directSum (ρ g x) i = ω (D.parameter i) g (D.directSum x i) := D.equiv i g x

end
end ACSP.Weil.Coordinates

namespace ACSP.OddDivision.Parameters
open Sp Sp.Parameter Weil Matrix
noncomputable section
variable {t ℓ : ℕ} [Fact t.Prime] {k V C : Type} [Field k] [CharP k ℓ]
    [IsAlgClosed k] [AddCommGroup V] [Module k V] [Finite C] {p : Parameters k t}
    {ρ : GroupSp (Fin 3) ℚ_[t] →* V ≃ₗ[k] V} {a : C → ℚ_[t]ˣ}

theorem rank_one (odd : t ≠ 2) (ne : ℓ ≠ t)
    (sm : ∀ x, IsLocallyConstant (fun g => ρ g x))
    (fixed : ∀ x, (∀ g, ρ g x = x) → x = 0)
    (rank : ∀ x M, M.IsSymm → freq p.D.add ρ M x → M.rank ≤ 1)
    (reps : ∀ b : ℚ_[t], b ≠ 0 → ∃ j s, s ≠ 0 ∧ b = (a j).val * s^2)
    {v : V} (nv : v ≠ 0) :
    ∃ h : ℓ = 2,
      let _ : CharP k 2 := h ▸ (inferInstance : CharP k ℓ)
      let A := p.base_of_odd odd
      Nonempty (Coordinates (Σ j, Index p.D ρ (a j).val) ρ (fun j => A.Ω (a j))) ∧
      ∃ j, ∃ T : Axis.Core k (Fin 3 → ℚ_[t]) →ₗ[k] V, Function.Injective T ∧
        ∀ g f, T (A.π (a j) g f) = ρ g (T f) := by
  have tk := CharP.cast_ne_zero_of_ne_of_prime k (Fact.out : t.Prime) ne
  have R := of_rank_bound p.D ρ t tk (Picard.padic_lim t) sm rank
  let A := p.base_of_odd odd
  have two := R.odd_residue A p.cond ℓ fixed v nv
  let _ : CharP k 2 := two ▸ (inferInstance : CharP k ℓ)
  obtain ⟨B⟩ := A.embedding (a := a) R fixed reps
  exact ⟨two,⟨B⟩,Base.constituent B nv⟩

end
end ACSP.OddDivision.Parameters
