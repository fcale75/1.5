import ACSP.ReciprocityRatio
import ACSP.GlobalLines

/-!
# The local input at each prescribed place

The place has absolute degree one. The inducing ratio on principal
units is the conclusion needed from the local principal series
argument. The trace and determinant identities and the value at w
are the local Galois compatibility input. There is no hypothesis on
the size of the residual image.
-/
namespace ACSP.TwoLines
open Balls ClassSet OddDivision Matrix
open scoped Matrix
noncomputable section
variable {T A G W K k : Type} [Group T] [TopologicalSpace T] [Group A] [Group G]
    [Group W] [NormedField K] [IsUltrametricDist K] [Field k]
    {Δ : Subgroup T} {Γ U : Subgroup A} {v : OddPlace T k Δ}
    {m : ℕ} {inc : GL (Fin 2) v.P →* A} {σ : order K →+* k}
    {z : Classes Γ U → K} {ρ : G →* GL (Fin 2) k} {j : W →* G} {I : Subgroup W}

structure LocalComparison (c : FullCharacter z v m inc σ)
    (ρ : G →* GL (Fin 2) k) (j : W →* G) (I : Subgroup W) where
  χ : v.Pˣ →* Kˣ
  a : v.F
  b : v.F
  ne : a ≠ b
  param : InducingRatio (Fintype.card v.F) (2*m) c.φ a b χ
  α : W →* kˣ
  β : W →* kˣ
  traces : ∀ g, (ρ (j g)).val.trace = (α g).val + (β g).val
  det : ∀ g, (ρ (j g)).val.det = (α g).val * (β g).val
  w : W
  wild : w ∈ I
  comp : Corresponds (Fintype.card v.F) σ χ (α w / β w)

theorem LocalComparison.pair [CharP k 2] {c : FullCharacter z v m inc σ}
    (A₀ : LocalComparison c ρ j I) (prime : (Fintype.card v.F).Prime) :
    ∃ p : LocalPair ρ j, p.w ∈ I ∧ p.size = (Fintype.card v.F)^(2*m+1) := by
  let l := Fintype.card v.F
  let _ : Fact l.Prime := ⟨prime⟩
  have odd : Odd l := prime.odd_of_ne_two (by
    intro eq
    exact v.card (by rw [eq,Nat.cast_ofNat,CharTwo.two_eq_zero]))
  have order := ratio_order (F := v.F) rfl odd v.add v.nt A₀.ne
    (on_units c.red A₀.param A₀.comp)
  have reg : A₀.α A₀.w ≠ A₀.β A₀.w := by
    intro bad
    simp only [bad,div_self',orderOf_one] at order
    exact (one_lt_pow₀ prime.one_lt (Nat.succ_ne_zero (2*m))).ne order
  exact ⟨⟨A₀.α,A₀.β,A₀.traces,A₀.det,A₀.w,reg⟩,A₀.wild,order⟩

end
end ACSP.TwoLines
