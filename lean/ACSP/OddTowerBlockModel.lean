import ACSP.OddTowerSmallRank

/-! # The three-variable stabilizer calculation implies the full embedding -/
namespace ACSP.Sp.PlaneTest
open Matrix Parameter Weil
open scoped Matrix
variable {J P k V : Type} [Fintype J] [DecidableEq J] [Field k]
    [AddCommGroup V] [Module k V] {ψ : P → kˣ}

section
variable [Field P] {ι : GroupSp (Fin 3) P →* GroupSp (Fin 3 ⊕ J) P}
    {ρ : GroupSp (Fin 3 ⊕ J) P →* V ≃ₗ[k] V}

def OnScales (ι : GroupSp (Fin 3) P →* GroupSp (Fin 3 ⊕ J) P) : Prop :=
  ∀ d : Pˣ, ι (levi (edit 1 d 0)) = levi (edit (.inl 1) d 0)

theorem from_small [NeZero (2:P)] (add : ∀ a b, ψ (a+b) = ψ a * ψ b)
    (c : P) (h : OnShears ι) (s : OnScales ι) (stab : Sp.StabTrivial add (ρ.comp ι) c) :
    StabTrivial add ρ c (.inl 0) := by
  apply stabilizer add ρ c (.inl 0) (r := .inl 1) (by simp)
  intro d x
  have fix : rowFixed (0 : Fin 3) (edit 1 d 0) :=
    other_row _ _ _ (by decide : (0 : Fin 3) ≠ 1)
  have e := stab (edit 1 d 0) ((rowFixed_iff _ _).mp fix) x
  by_contra ne
  let y := ρ (levi (edit (Sum.inl (1 : Fin 3) : Fin 3 ⊕ J) d 0)) x - x
  have occ : frequency add ρ (point c (first (.inl 0) P)) y := by
    change (atFirst add ρ c (.inl 0)).mkQ y ≠ 0
    rw [show y = _ - x from rfl,map_sub]
    exact sub_ne_zero.mpr ne
  have small := restrict_frequency add ρ h occ
  have eq : (point c (first (Sum.inl (0 : Fin 3) : Fin 3 ⊕ J) P)).toBlocks₁₁ =
      Shear.point c (Sp.first P) := by
    rw [point_first,Sp.point_first]
    ext i j
    simp [toBlocks₁₁,single_apply]
  rw [eq] at small
  apply small
  change (Sp.atFirst add (ρ.comp ι) c).mkQ y = 0
  unfold y
  rw [← s d,map_sub]
  exact sub_eq_zero.mpr e

end

variable [NontriviallyNormedField P] [ProperSpace P] [CharZero P] [CharP k 2] [IsAlgClosed k]
    {O : Subring P} (A : Base O ψ) {ι : GroupSp (Fin 3) P →* GroupSp (Fin 3 ⊕ J) P}
    {ρ : GroupSp (Fin 3 ⊕ J) P →* V ≃ₗ[k] V}

theorem block_embedding (val : ∀ a : P, a ∈ O ∨ a⁻¹ ∈ O)
    (h : OnShears ι) (s : OnScales ι) (ct : Continuous ι) (R : LocalRank A.add ρ) :
    ∃ L : Type, Nonempty (Coordinates L ρ (A.action (.inl 0))) := by
  apply embedding A (.inl 0) val R
  have : CompactSpace O := isCompact_iff_compactSpace.mp A.integral.compact
  obtain ⟨r,ne,lim⟩ := Gauss.order A val
  have nz : (r:P) ≠ 0 := Nat.cast_ne_zero.mpr (fun h => ne (by rw [h,Nat.cast_zero]))
  let D := A.data val r nz lim
  have small := small_rank h ct (of_rank_bound D ρ r ne lim R.smooth R.rank)
  have := Base.topology (Fin 2) P
  intro c
  let M := A.two D.lc c
  exact from_small A.add c.val h s
    (M.model.stab small c.ne_zero (M.at_origin CharTwo.two_eq_zero))

end ACSP.Sp.PlaneTest
