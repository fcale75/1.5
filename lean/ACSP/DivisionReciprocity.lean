import ACSP.PrimeGenerator
import ACSP.Anticyclotomic

/-!
# Global reciprocity in the division case

Apply reciprocity to the two conjugate places above r, the two
above t, and the fixed exceptional units. The relation is required
for characters unramified at all conjugates of the chosen inertia
groups outside the list. The inversion law proves this condition
from triviality on each chosen inertia group. The local
map at t must realize the image of wild inertia on integral units.
-/
namespace ACSP.TwoLines
open Matrix
open scoped Matrix
noncomputable section

variable {k G Y W J : Type} [Field k] [Group G] [TopologicalSpace G] [Group Y] [Group W]
    [Fintype J] {p : ℕ} [Fact p.Prime] {ε : Quadratic G}
    {j : W →* G} {r : Y →* G} {N : Subgroup G} {I : Subgroup W}
    {split : ∀ g, ε (j g) = 1} {atR : ∀ g, ε (r g) = 1}
    {D : PrimeGenerator p} {E : J → Exceptional p}

theorem Anti.unram_conjugate {ξ : ε.ker →* kˣ} (h : Anti ε N r ξ)
    (a : G) (x : ε.ker) (hx : x.val ∈ N) :
    ξ (MulAut.conjNormal a x) = 1 := by
  by_cases ha : ε a = 1
  · let u : ε.ker := ⟨a,ha⟩
    have eq : MulAut.conjNormal a x = u * x * u⁻¹ := Subtype.ext rfl
    rw [eq,map_mul,map_inv,map_mul,h.unram x hx,mul_one,mul_inv_cancel]
  rw [h.inv a ha,h.unram x hx,inv_one]

structure Reciprocity (k : Type) [Field k] (N : Subgroup G) (I : Subgroup W)
    (split : ∀ g, ε (j g) = 1) (atR : ∀ g, ε (r g) = 1)
    (D : PrimeGenerator p) (E : J → Exceptional p) where
  g : G
  outside : ε g ≠ 1
  left : Y
  right : Y
  conjugate : W
  artin : ∀ ξ : ε.ker →* kˣ, IsLocallyConstant ξ →
    (∀ a : G, ∀ x : ε.ker, x.val ∈ N → ξ (MulAut.conjNormal a x) = 1) →
    ∃ (χ : ℤ_[p]ˣ →* kˣ) (θ : ∀ i, (E i).U →* kˣ),
      IsLocallyConstant χ ∧ (∀ i, IsLocallyConstant (θ i)) ∧
      (∀ w ∈ I, ∃ u, χ u = ξ (above ε j split w)) ∧
      χ D.w = ξ (above ε j split conjugate) ∧
      ξ (above ε r atR left) * ξ (MulAut.conjNormal g (above ε r atR right)) *
        χ D.u * ξ (MulAut.conjNormal g (above ε j split conjugate)) *
        (∏ i, θ i (E i).value) = 1

theorem Reciprocity.uniform (C : Reciprocity k N I split atR D E) (odd : p ≠ 2) :
    ∃ d : ℕ, ∀ ξ : ε.ker →* kˣ, Anti ε N r ξ → ∀ w ∈ I,
      orderOf (ξ (above ε j split w)) ≤ d := by
  obtain ⟨d,bd⟩ := D.bounded (k := k) odd E
  refine ⟨d,fun ξ h w hw => ?_⟩
  obtain ⟨χ,θ,lc,sm,wild,eq,prod⟩ := C.artin ξ h.lc h.unram_conjugate
  obtain ⟨u,hu⟩ := wild w hw
  rw [← hu]
  apply bd χ lc θ sm _ u
  rw [h.inv _ C.outside,h.inv _ C.outside,
    h.trivial _ ⟨C.left,rfl⟩,h.trivial _ ⟨C.right,rfl⟩,inv_one,one_mul,one_mul,
    ← eq,← div_eq_mul_inv] at prod
  exact prod

theorem Unbounded.division [CharP k 2] (C : Reciprocity k N I split atR D E)
    (odd : p ≠ 2) : ¬ Unbounded ε N j I (TraceZero (k := k) r) := by
  intro many
  obtain ⟨d,bd⟩ := C.uniform odd
  obtain ⟨ξ,h,w,hw,big⟩ := many.character split (d+1)
  exact (Nat.not_succ_le_self d) (big.trans (bd ξ h w hw))

end
end ACSP.TwoLines
