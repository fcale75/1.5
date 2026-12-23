import ACSP.CoordinateObstruction
import ACSP.ResidueOrder
import ACSP.ConductorScaling

/-! No homomorphism from the symplectic group itself can implement
the Schrödinger covariance in characteristic zero. This applies to
every nonempty polarization, without continuity of the action. -/
namespace ACSP.Sp.Parameter
open Matrix Weil
noncomputable section
variable {I k P : Type} [Fintype I] [DecidableEq I] [Field k]
    [NontriviallyNormedField P] [ProperSpace P] [CharZero P]
    {O : Subring P} {ψ : Multiplicative P →* kˣ}
    {lc : IsLocallyConstant (fun t : P => ψ (.ofAdd t))}
    {ω : GroupSp I P →* Test k I P ≃ₗ[k] Test k I P}

theorem Covariant.two_zero (cov : Covariant lc ω) (j : I)
    (ball : ∀ x, x ∈ O ↔ ‖x‖ ≤ 1) (op : IsOpen (O : Set P)) (half : (2:P)⁻¹ ∈ O)
    (nt : ∃ t, ψ (.ofAdd t) ≠ 1) : (2:k) = 0 := by
  obtain ⟨c,h⟩ := conductor_scale ball lc nt
  have int : Integral O := ⟨fun x => (ball x).mp,op⟩
  let χ (x : P) := scaled ψ c.val (.ofAdd x)
  have A : Base O χ :=
    ⟨fun a b => by unfold χ; rw [ofAdd_add,map_mul],int,h.integral,h.detect,half⟩
  have cv := cov.rescale (lc' := A.lc 1) c (fun t => by
    change χ (1*t) = ψ (.ofAdd (c.val*t))
    rw [one_mul]
    rfl)
  have val (a : P) : a ∈ O ∨ a⁻¹ ∈ O := by
    rw [ball,ball,norm_inv]
    exact (le_total ‖a‖ 1).imp_right inv_le_one_of_one_le₀
  let _ : CompactSpace O := isCompact_iff_compactSpace.mp int.compact
  let _ := Gauss.local_ring val
  have := Gauss.finite_residue int
  let _ := Fintype.ofFinite (IsLocalRing.ResidueField O)
  obtain ⟨π,res⟩ := Gauss.principal int val
  obtain ⟨χ₀,C⟩ := res.character A
  exact Gauss.Coordinate.obstruction j C (Gauss.Coordinate.model_of_covariance cv) (A.indicator I)

end
end ACSP.Sp.Parameter
