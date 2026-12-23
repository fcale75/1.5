import ACSP.OddTowerFour

/-! # Embedding for any prescribed four representatives -/
namespace ACSP.Sp.PlaneTest
open Matrix Parameter Weil
open scoped Matrix
variable {J P k V : Type} [Fintype J] [DecidableEq J] [Field k]
    [AddCommGroup V] [Module k V] {ψ : P → kˣ}
variable [NontriviallyNormedField P] [ProperSpace P] [CharZero P] [CharP k 2] [IsAlgClosed k]
    {O : Subring P} (A : Base O ψ) {ι : GroupSp (Fin 3) P →* GroupSp (Fin 3 ⊕ J) P}
    {ρ : GroupSp (Fin 3 ⊕ J) P →* V ≃ₗ[k] V}

theorem four_models (a : Bool × Bool → Pˣ) (rep : Represents a) (val : ∀ a : P, a ∈ O ∨ a⁻¹ ∈ O)
    (h : OnShears ι) (s : OnScales ι) (ct : Continuous ι) (R : LocalRank A.add ρ) :
    ∃ L : Type, Nonempty (Coordinates L ρ (fun j => A.action (.inl 0) (a j))) := by
  have : CompactSpace O := isCompact_iff_compactSpace.mp A.integral.compact
  obtain ⟨r,ne,lim⟩ := Gauss.order A val
  have nz : (r:P) ≠ 0 := Nat.cast_ne_zero.mpr (fun h => ne (by rw [h,Nat.cast_zero]))
  let D := A.data val r nz lim
  have big := of_rank_bound D ρ r ne lim R.smooth R.rank
  have small := small_rank h ct big
  have := Base.topology (Fin 2) P
  have stab (c : Pˣ) : StabTrivial D.add ρ c.val (.inl 0) := by
    let M := A.two D.lc c
    exact from_small D.add c.val h s
      (M.model.stab small c.ne_zero (M.at_origin CharTwo.two_eq_zero))
  exact ⟨_,big.coordinates R.fixed (fun j => (a j).ne_zero) rep.1
    (fun j => A.action (.inl 0) (a j)) (fun j => scalar A (.inl 0) (a j))
    (fun j => stab (a j))⟩

end ACSP.Sp.PlaneTest
