import ACSP.DepthOddCounts

/-! # An odd-period difference generates a module with no trivial quotient -/
namespace ACSP.Sp.Parameter.Depth
open Module Weil
noncomputable section
variable {k V G : Type} [Field k] [AddCommGroup V] [Module k V] [Group G]
    (ρ : G →* V ≃ₗ[k] V)

def orbit (x : V) := Submodule.span k (Set.range (fun g => ρ g x))

theorem orbit_mem (x : V) : x ∈ orbit ρ x :=
  Submodule.subset_span ⟨1,by simp⟩

theorem orbit_stable (x : V) : Stable ρ (orbit ρ x) := Generation.orbit_stable ρ x

def Cancels (x : V) : Prop :=
  ∃ (g : G) (n : ℕ), (n:k) ≠ 0 ∧ ∑ j ∈ Finset.range n, ρ (g^j) x = 0

theorem difference_cancels (g : G) (y : V) (n : ℕ) (unit : (n:k) ≠ 0)
    (period : ρ (g^n) y = y) : Cancels ρ (ρ g y - y) := by
  refine ⟨g,n,unit,?_⟩
  have e (j : ℕ) : ρ (g^j) (ρ g y - y) = ρ (g^(j+1)) y - ρ (g^j) y := by
    rw [map_sub,pow_succ,map_mul,LinearEquiv.mul_apply]
  simp only [e]
  rw [Finset.sum_range_sub (fun j => ρ (g^j) y),period,pow_zero,map_one]
  exact sub_self _

variable {ρ} {x : V} (cancel : Cancels ρ x)

include cancel in
theorem not_fixed (nz : x ≠ 0) : ¬ ∀ g, ρ g x = x := by
  obtain ⟨g,n,unit,e⟩ := cancel
  intro fix
  simp only [fix,Finset.sum_const,Finset.card_range,← Nat.cast_smul_eq_nsmul k] at e
  exact (smul_ne_zero unit nz) e

include cancel in
theorem no_line (l : V →ₗ[k] k) (eq : ∀ g, l (ρ g x) = l x) :
    (orbit ρ x).map l ≠ ⊤ := by
  obtain ⟨g,n,unit,e⟩ := cancel
  have z := congrArg l e
  rw [map_sum,map_zero] at z
  simp only [eq,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at z
  have h := (mul_eq_zero.mp z).resolve_left unit
  have sub : orbit ρ x ≤ l.ker := by
    apply (Submodule.span_le).mpr
    rintro _ ⟨a,rfl⟩
    exact LinearMap.mem_ker.mpr ((eq a).trans h)
  intro top
  obtain ⟨y,hy,e'⟩ := (show (1:k) ∈ (orbit ρ x).map l by rw [top]; trivial)
  exact one_ne_zero (e'.symm.trans (LinearMap.mem_ker.mp (sub hy)))

end
end ACSP.Sp.Parameter.Depth
