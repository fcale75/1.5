import ACSP.AlbertExponent

/-! # Perfectness of the rational Albert group from strong approximation and inversion -/
namespace ACSP.Arithmetic
open Hermitian Cayley Cayley.Double Characters Module
noncomputable section
variable {ι R : Type} [Group R] {L : LocalGroups ι} {ρ : R →* L.H}

theorem perfect_of_eighth [Nonempty ι] (dense : DenseRange ρ) (csp : ∀ v, InvertedAt ρ v)
    (eight : ∀ f : R →* Multiplicative Tor, ∀ x, f x ^ 8 = 1) : Group.IsPerfect R := by
  apply perfect_of_fourth dense csp
  intro f x
  let g := (powMonoidHom (α := Multiplicative Tor) 2).comp f
  have four (y) : g y ^ 4 = 1 := by
    change (f y ^ 2) ^ 4 = 1
    rw [← pow_mul]
    exact eight f y
  have := torsion_character g four
  have h := rational_finite_quotient dense csp g.rangeRestrict x
  have t : f x ^ 2 = 1 := congrArg (fun z : g.range => z.val) h
  rw [show 4 = 2*2 from rfl,pow_mul,t,one_pow]

variable {F O : Type} [Field F] [CharZero F] [NonAssocRing O] [Module F O] [StarRing O]
    [IsScalarTower F O O] [SMulCommClass F O O] [Nontrivial O] [FiniteDimensional F O]
    {d : Fˣ} {S : ScalarStar F O} (M : Composition F O) (ξ : F →+* ℝ)
    (pos : ∀ ν : F →+* ℝ, ∀ x : O, x ≠ 0 → 0 < ν (M.norm x))
local notation "G" => automorphisms (weights d) S

include pos in
theorem albert_perfect [Nonempty ι] (dim : finrank F O = 8) (norms : PositiveNorms F)
    (neg : ξ d.val < 0) (other : ∀ ν : F →+* ℝ, ν ≠ ξ → 0 < ν d.val)
    {δ : G →* L.H} (dense : DenseRange δ) (higher : ∀ v, InvertedAt δ v) : Group.IsPerfect G :=
  perfect_of_eighth dense higher (Corner.rational_eighth M ξ pos dim norms neg other)

end
end ACSP.Arithmetic
