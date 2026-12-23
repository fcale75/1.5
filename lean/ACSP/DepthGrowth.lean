import ACSP.DepthTwoOrbits

/-! # Lower bounds at level three from two distinct eigenspaces at level one -/
namespace ACSP.Sp.Parameter.Depth
open NumberField IsDedekindDomain HeightOneSpectrum IsLocalRing
open Filter Topology Module
noncomputable section
attribute [local instance] Hermitian.PrimeTopology.field Hermitian.PrimeTopology.charZero
  FiniteIdeles.proper
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
local notation "K" => v.adicCompletion F
local notation "R" => v.adicCompletionIntegers F
variable {I : Type} [Fintype I] [DecidableEq I] {k : Type} [Field k] [CharP k 2]
    {ψ : v.adicCompletion F → kˣ} (A : Base (v.adicCompletionIntegers F).toSubring ψ)
    (i : I) {c π : (v.adicCompletion F)ˣ}
    (p : Valued.v π.val = WithZero.exp (-1 : ℤ))
open Weil
variable {V : Type} [AddCommGroup V] [Module k V]
    (ρ : GroupSp I (v.adicCompletion F) →* V ≃ₗ[k] V)
    (U : Submodule k V)
local notation "Q₀" => Ideal.absNorm v.asIdeal ^ Fintype.card I
variable (avg : Average (v.adicCompletionIntegers F).toSubring π ρ)
    (fin : ∀ j : ℕ, 0 < j →
      FiniteDimensional k (fixedSpace (v.adicCompletionIntegers F).toSubring (π.val^j) ρ))
    (vis : Visible v A i ρ)

include p avg fin vis in
theorem two_jump (two : TwoOrbits ρ (fixedSpace (R).toSubring (π.val^1) ρ)) :
    finrank k (fixedSpace (R).toSubring (π.val^2) ρ) + 2 * jump (Q₀) ≤
      finrank k (fixedSpace (R).toSubring (π.val^3) ρ) := by
  obtain ⟨x,y,hx,hy,nx,ny,cx,cy,d⟩ := two
  have a := orbit_jump v A i p ρ avg fin vis nx cx hx
  have b := orbit_jump v A i p ρ avg fin vis ny cy hy
  have := fin 2 (by decide)
  have := fin 3 (by decide)
  have h := growth_le (orbit ρ x ⊔ orbit ρ y) (fixed_le v p ρ 2)
  rw [dim_fixed_sum ρ (orbit_stable ρ x) (orbit_stable ρ y) d,
    dim_fixed_sum ρ (orbit_stable ρ x) (orbit_stable ρ y) d] at h
  rw [show (2:ℕ)+1 = 3 by rfl] at h
  unfold heights at a b
  omega

end
end ACSP.Sp.Parameter.Depth

namespace ACSP.Sp.Parameter.Depth
open NumberField IsDedekindDomain HeightOneSpectrum IsLocalRing
open Filter Topology Module
noncomputable section
attribute [local instance] Hermitian.PrimeTopology.field Hermitian.PrimeTopology.charZero
  FiniteIdeles.proper
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
local notation "K" => v.adicCompletion F
local notation "R" => v.adicCompletionIntegers F
variable {I : Type} [Fintype I] [DecidableEq I] {k : Type} [Field k] [CharP k 2]
    {ψ : v.adicCompletion F → kˣ} (A : Base (v.adicCompletionIntegers F).toSubring ψ)
    (i : I) {c π : (v.adicCompletion F)ˣ}
    (p : Valued.v π.val = WithZero.exp (-1 : ℤ))
open Kernel Levels
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous Sp.symplectic_topology
variable {S G : Type} [Group S] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [TotallyDisconnectedSpace G] {δ : S →* G} {U : OpenSubgroup G}
    [Group.FG (Arithmetic.lattice δ U)] (D : Tower δ U I (v.adicCompletionIntegers F).toSubring)
local notation "Q₀" => Ideal.absNorm v.asIdeal ^ Fintype.card I

include p in
theorem lattice_jump (vis : Visible v A i (D.representation k))
    (two : TwoOrbits (D.representation k)
      (fixedSpace (R).toSubring (π.val^1) (D.representation k))) :
    hOne v p D k 2 + 2 * jump (Q₀) ≤ hOne v p D k 3 := by
  rw [(lattice_comparison v A p D (j := 2) (by decide)).2,
    (lattice_comparison v A p D (j := 3) (by decide)).2]
  exact two_jump v A i p _ (local_average v A p _ D.smooth)
    (fun _ pos => (lattice_comparison v A p D pos).1) vis two

end
end ACSP.Sp.Parameter.Depth
