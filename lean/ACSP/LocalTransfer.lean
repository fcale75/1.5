import ACSP.DegreeOneSeries

/-!
# What is required from the local automorphic and Galois representations

The local component is a smooth irreducible quotient of the
translates of the chosen form. In a principal series its two
Galois characters give the local trace and determinant, and their
ratio agrees with the inducing ratio at the image of 1+p. No
principal series embedding or ramification bound is assumed.
-/
namespace ACSP.TwoLines
open Matrix Balls Picard Picard.GLTwo ClassSet OddDivision Filter Topology Weil
open scoped Matrix
noncomputable section

variable {T A G W K k : Type} [Group T] [TopologicalSpace T] [Group A] [Group G]
    [Group W] [NormedField K] [IsUltrametricDist K] [Field k]
    {Δ : Subgroup T} {Γ U : Subgroup A} {v : OddPlace T k Δ}
    {m : ℕ} {inc : GL (Fin 2) v.P →* A} {σ : order K →+* k}
    {z : Classes Γ U → K} {ρ : G →* GL (Fin 2) k} {j : W →* G} {I : Subgroup W}
    {e : T →* A}

structure LocalTransfer (v : OddPlace T k Δ) (z : Classes Γ U → K)
    (inc : GL (Fin 2) v.P →* A) (σ : order K →+* k)
    (ρ : G →* GL (Fin 2) k) (j : W →* G) (I : Subgroup W) where
  [space : TopologicalSpace v.P]
  [ring : IsTopologicalRing v.P]
  [sep : T2Space v.P]
  [td : TotallyDisconnectedSpace v.P]
  [compact : CompactSpace v.O]
  unif : v.π.val = (Fintype.card v.F : v.P)
  lim : Tendsto (fun n : ℕ => v.π.val^n) atTop (𝓝 0)
  V : Type
  [add : AddCommGroup V]
  [module : Module K V]
  τ : GL (Fin 2) v.P →* V ≃ₗ[K] V
  x : V
  nx : x ≠ 0
  factor : LocalFactor (v := v) z inc τ x
  sm : ∀ y, IsLocallyConstant (fun g => τ g y)
  irr : ∀ W, Stable τ W → W ≠ ⊥ → W = ⊤
  compatibility : ∀ y, y ≠ 0 → ∀ B : Series v.O τ y,
    ∃ α β : W →* kˣ, (∀ g, (ρ (j g)).val.trace = (α g).val + (β g).val) ∧
      (∀ g, (ρ (j g)).val.det = (α g).val * (β g).val) ∧
      ∃ w ∈ I, Corresponds (Fintype.card v.F) σ (GLTwo.quotient B.χ) (α w / β w)

theorem LocalTransfer.comparison [CharZero K] [IsAlgClosed K]
    (L : LocalTransfer v z inc σ ρ j I) (prime : (Fintype.card v.F).Prime)
    (D : AtLevel e U v m inc) (c : FullCharacter z v m inc σ) :
    Nonempty (LocalComparison c ρ j I) := by
  let _ : Fact (Fintype.card v.F).Prime := ⟨prime⟩
  let _ := L.space
  let _ := L.ring
  let _ := L.sep
  let _ := L.td
  let _ := L.compact
  let _ := L.add
  let _ := L.module
  obtain ⟨y,ny,B,a,b,ne,param⟩ := c.inducing D L.factor L.nx rfl L.unif L.lim L.sm L.irr
  obtain ⟨α,β,tr,det,w,wild,comp⟩ := L.compatibility y ny B
  exact ⟨⟨_,a,b,ne,param,α,β,tr,det,w,wild,comp⟩⟩

end
end ACSP.TwoLines
