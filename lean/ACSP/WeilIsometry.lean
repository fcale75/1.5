import ACSP.WeilNormCharacter

/-! # Covariance and the central sign imply preservation of the standard lattice -/
namespace ACSP.Sp.Parameter
open Matrix Weil Weil.LatticeTest IsLocalRing
noncomputable section
variable {I P : Type} [Fintype I] [DecidableEq I] [NontriviallyNormedField P]
set_option maxHeartbeats 1800000
variable {E : Type} [NormedField E] [IsUltrametricDist E]
local notation "O" => Hecke.integers E
open Schwartz
variable {χ : Multiplicative P →* (Hecke.integers E)ˣ}
    (lc : IsLocallyConstant (fun t : P => χ (.ofAdd t)))
local notation "ι" => residueMap (O) E (I → P)
local notation "ψ" => reduce_lc (algebraMap (O) E) lc
variable {G : Type} [Group G] (p : G →* GroupSp I P)
    (π : G →* Test E I P ≃ₗ[E] Test E I P)

/-- The characteristic-zero conditions on the Weil action. There is no
condition on an integral model of the representation. -/
structure SignedAction : Prop where
  onto : Function.Surjective p
  sign : ∀ g, p g = 1 → ∀ f, π g f = f ∨ π g f = -f
  covariance : ∀ g v t f, π g (S (ψ) v t f) = S (ψ) (act (p g) v) t (π g f)

variable [CharZero P] [LocallyCompactSpace P] [TotallyDisconnectedSpace P]

theorem SignedAction.isometric (h : SignedAction lc p π)
    (nt : ∃ t, reduce (residue (O)) χ (.ofAdd t) ≠ 1) (g : G) (f : Test E I P) :
    maximum (π g f) = maximum f := by
  obtain ⟨φ,one⟩ := Axis.exists_test_one E (I → P)
  have nz : φ ≠ 0 := by
    intro e
    rw [e] at one
    exact zero_ne_one one
  have : Group.IsPerfect (GroupSp I P) := Sp.perfect
  refine perfect_multiplier p h.onto maximum φ (maximum_pos nz).ne' (fun u => π u)
    (fun z => by rw [map_one]; rfl)
    (fun u w z => by rw [map_mul,LinearEquiv.mul_apply])
    (fun u => norm_multiplier lc nt (π u) (p u) (fun v => h.covariance u v 0) φ nz) ?_ g f
  intro u hu
  rcases h.sign u hu φ with e|e
  · rw [e]
  · rw [e,maximum_neg]

theorem SignedAction.preserves (h : SignedAction lc p π)
    (nt : ∃ t, reduce (residue (O)) χ (.ofAdd t) ≠ 1)
    (g : G) (f : LatticeTest (O) (I → P)) :
    ∃ b : LatticeTest (O) (I → P), ι b = π g (ι f) :=
  integral_of_maximum _ ((h.isometric lc p π nt g _).trans_le (maximum_integral f))

end
end ACSP.Sp.Parameter
