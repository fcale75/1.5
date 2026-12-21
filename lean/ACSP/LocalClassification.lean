import ACSP.ResidueOrder
import ACSP.SplitOscillator

/-!
# The local classification without a residue-field hypothesis

Assume the base character has conductor the valuation ring and
two is invertible there. Compactness supplies the finite residue
field and a uniformizer. No model, cover or classification theorem
about representations of the local group is assumed.
-/
namespace ACSP.Sp.Parameter.Base
open Weil Filter Topology
noncomputable section
variable {k P V C : Type} [NontriviallyNormedField P] [CharZero P] [ProperSpace P]
    [Field k] [AddCommGroup V] [Module k V]
    {O : Subring P} {ψ : P → kˣ} (A : Base O ψ)
    (val : ∀ a : P, a ∈ O ∨ a⁻¹ ∈ O)
    {ρ : GroupSp (Fin 3) P →* V ≃ₗ[k] V} {a : C → Pˣ}

def data (q : ℕ) (nz : (q:P) ≠ 0) (lim : Tendsto (fun n : ℕ => (q:P)^n) atTop (𝓝 0)) :
    CharacterData ψ where
  add := A.add
  lc := by simpa [char] using A.lc 1
  nt := by simpa [char] using A.nt one_ne_zero
  O := O
  compact := isCompact_iff_compactSpace.mp A.integral.compact
  valuation := val
  conductor x h := A.detect x fun y hy => h ⟨y,hy⟩
  t := q
  nz := nz
  lim := lim

variable [IsAlgClosed k] (ℓ : ℕ) [CharP k ℓ]
    (sm : ∀ x, IsLocallyConstant (fun g => ρ g x))
    (fixed : ∀ x, (∀ g, ρ g x = x) → x = 0)
    (rank : ∀ x M, M.IsSymm → freq A.add ρ M x → M.rank ≤ 1)
    {v : V} (nv : v ≠ 0)
include val sm fixed rank nv

theorem rank_one_characteristic :
    ℓ = 2 ∧ ∃ D : CharacterData ψ, D.O = O ∧ SmallRank D ρ := by
  let _ : CompactSpace O := isCompact_iff_compactSpace.mp A.integral.compact
  let _ := Gauss.local_ring val
  have := Gauss.finite_residue A.integral
  let _ := Fintype.ofFinite (IsLocalRing.ResidueField O)
  obtain ⟨q,ne,lim⟩ := Gauss.order A val
  have nz : (q:P) ≠ 0 := Nat.cast_ne_zero.mpr (fun h => ne (by rw [h,Nat.cast_zero]))
  let D := A.data val q nz lim
  have R := of_rank_bound D ρ q ne lim sm rank
  obtain ⟨π,res⟩ := Gauss.principal A.integral val
  exact ⟨R.characteristic_two A res ℓ fixed v nv,D,rfl,R⟩

theorem classification [Finite C]
    (reps : ∀ b : P, b ≠ 0 → ∃ j s, s ≠ 0 ∧ b = (a j).val * s^2) :
    ∃ h : ℓ = 2,
      let _ : CharP k 2 := h ▸ (inferInstance : CharP k ℓ)
      (∃ J : Type, Nonempty (Coordinates J ρ (fun j => A.Ω (a j)))) ∧
      ∃ j, ∃ T : Axis.Core k (Fin 3 → P) →ₗ[k] V, Function.Injective T ∧
        ∀ g f, T (A.π (a j) g f) = ρ g (T f) := by
  obtain ⟨two,D,_,R⟩ := A.rank_one_characteristic val ℓ sm fixed rank nv
  let _ : CharP k 2 := two ▸ (inferInstance : CharP k ℓ)
  obtain ⟨B⟩ := A.embedding (a := a) R fixed reps
  exact ⟨two,⟨_,⟨B⟩⟩,constituent B nv⟩

end
end ACSP.Sp.Parameter.Base
