import ACSP.DepthMultiplicity
import ACSP.DepthAway

/-! # Recovering the whole tower from the first level when two orbits suffice -/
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

def FromFirst (k : Type) [Field k] : Prop :=
  OddNormalizer v D →
  TwoOrbits (D.representation k) (fixedSpace (R).toSubring (π.val^1) (D.representation k)) →
  hOne v p D k 1 < ((Q₀)-1)/2 * 3 →
  ∀ j : ℕ, 0 < j →
    hOne v p D k j + ((Q₀)+1) = ((Q₀)+1) * (Q₀)^(j-1) + hOne v p D k 1

include p in
theorem from_first {J : Type} (m : Weil.Coordinates J (D.globalAction k) (A.action i)) :
    FromFirst v p D k := by
  intro normal two small j pos
  obtain ⟨a,b,f,e⟩ := from_coordinates v A i p D m
  have vis := visible_of_coordinates v A i D m
  have growth := lattice_jump v A i p D vis two
  have big := residue_bound v A i
  have cube : 3*(Q₀) ≤ (Q₀)^3 := by
    calc
      _ ≤ (Q₀)*(Q₀) := Nat.mul_le_mul_right _ big
      _ = (Q₀)^2 := (sq _).symm
      _ ≤ (Q₀)^3 := Nat.pow_le_pow_right (by omega) (by decide)
  have high : 0 < jump (Q₀) := by unfold jump; omega
  have b₁ := multiplicity f small growth high
  have all := closed_dimensions f b₁ (e normal).1 (residue_odd v (I := I) A)
  have init := all 1 (by decide)
  norm_num at init
  have step := all j pos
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
variable {k : Type} [Field k] [CharP k 2]
    {ψ : v.adicCompletion F → kˣ} (A : Base (v.adicCompletionIntegers F).toSubring ψ)
    {c π : (v.adicCompletion F)ˣ}
    (p : Valued.v π.val = WithZero.exp (-1 : ℤ))
open Kernel Levels
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous Sp.symplectic_topology
variable {S G : Type} [Group S] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [TotallyDisconnectedSpace G] {δ : S →* G} {U : OpenSubgroup G}
    (D : Tower δ U (Fin 3) (v.adicCompletionIntegers F).toSubring)
local notation "Q₀" => Ideal.absNorm v.asIdeal ^ 3
variable [IsAlgClosed k]

include p in
theorem rank_to_first (gen : Arithmetic.Generated δ) (ct : Continuous D.place.incl)
    (cent : D.Central) (rank : D.Low A) : FromFirst v p D k := by
  have := Arithmetic.Generated.fg δ U D.compact gen
  obtain ⟨J,⟨m⟩⟩ := global_coordinates A D (R).mem_or_inv_mem ct cent rank
  exact from_first v A 0 p D m

end
end ACSP.Sp.Parameter.Depth
