import ACSP.OddTowerNormal

/-! # Triviality on the twisted quotient from one diagonal subgroup -/
namespace ACSP.Sp.PlaneTest
open Matrix
open scoped Matrix
variable {I P k V : Type*} [Fintype I] [DecidableEq I] [Field P] [Field k]
    [AddCommGroup V] [Module k V] {ψ : P → kˣ} (add : ∀ a b, ψ (a+b) = ψ a * ψ b)
    (ρ : GroupSp I P →* V ≃ₗ[k] V) (c : P) (i : I)

def trivialAction : Subgroup (GL I P) where
  carrier := {A | ∀ x : V, value add ρ c i A x = (atFirst add ρ c i).mkQ x}
  one_mem' := by intro x; simp [value]
  mul_mem' := by
    intro A B hA hB x
    rw [mul_value,hA]
    exact hB x
  inv_mem' := by
    intro A hA x
    have e := hA (ρ (levi A⁻¹) x)
    rw [← mul_value,mul_inv_cancel] at e
    simpa [value] using e.symm

theorem respect {A : GL I P} (h : rowFixed i A)
    {x y : V} (eq : (atFirst add ρ c i).mkQ x = (atFirst add ρ c i).mkQ y) :
    value add ρ c i A x = value add ρ c i A y := by
  by_contra ne
  have h' := (detects_point add ρ c i A (x-y)).mp (by rw [map_sub]; exact sub_ne_zero.mpr ne)
  rw [(rowFixed_iff i A).mp h] at h'
  apply h'
  change (atFirst add ρ c i).mkQ (x-y) = 0
  rw [map_sub,eq,sub_self]

theorem stabilizer [NeZero (2:P)] {r : I} (hr : i ≠ r)
    (scale : ∀ d : Pˣ, edit r d 0 ∈ trivialAction add ρ c i) :
    StabTrivial add ρ c i := by
  intro M hm
  refine generate_fixed (trivialAction add ρ c i) hr scale ?_ M ((rowFixed_iff i M).mpr hm)
  intro A B C ha hb eq x
  obtain ⟨y,rfl⟩ := (ρ (levi A)).surjective x
  rw [← mul_value,← eq,mul_value]
  exact respect add ρ c i ha (hb y)

end ACSP.Sp.PlaneTest
