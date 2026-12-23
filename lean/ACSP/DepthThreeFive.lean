import ACSP.DepthFirstLevel

/-! # The two numerical specializations of the first-level criterion -/
namespace ACSP.Sp.Parameter.Depth
open NumberField IsDedekindDomain HeightOneSpectrum IsLocalRing
open Filter Topology Module
noncomputable section
attribute [local instance] Hermitian.PrimeTopology.field Hermitian.PrimeTopology.charZero
  FiniteIdeles.proper
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
local notation "K" => v.adicCompletion F
local notation "R" => v.adicCompletionIntegers F
variable {k : Type} [Field k]
    {ψ : v.adicCompletion F → kˣ} (A : Base (v.adicCompletionIntegers F).toSubring ψ)
    {c π : (v.adicCompletion F)ˣ}
    (p : Valued.v π.val = WithZero.exp (-1 : ℤ))
open Kernel Levels
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous Sp.symplectic_topology
variable {S G : Type} [Group S] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] {δ : S →* G} {U : OpenSubgroup G}
    (D : Tower δ U (Fin 3) (v.adicCompletionIntegers F).toSubring)
local notation "Q₀" => Ideal.absNorm v.asIdeal ^ 3

theorem FromFirst.three
    (h : FromFirst v p D k) (normal : OddNormalizer v D)
    (two : TwoOrbits (D.representation k)
      (fixedSpace (v.adicCompletionIntegers F).toSubring (π.val^1) (D.representation k)))
    (norm : Ideal.absNorm v.asIdeal = 3)
    (one : hOne v p D k 1 = 28) (j : ℕ) (pos : 0 < j) :
    hOne v p D k j = 28 * 27^(j-1) := by
  have e := h normal two (by norm_num [one,norm]) j pos
  norm_num [one,norm] at e
  omega

theorem FromFirst.five
    (h : FromFirst v p D k) (normal : OddNormalizer v D)
    (two : TwoOrbits (D.representation k)
      (fixedSpace (v.adicCompletionIntegers F).toSubring (π.val^1) (D.representation k)))
    (norm : Ideal.absNorm v.asIdeal = 5)
    (one : hOne v p D k 1 = 128) (j : ℕ) (pos : 0 < j) :
    hOne v p D k j = 126 * 125^(j-1) + 2 := by
  have e := h normal two (by norm_num [one,norm]) j pos
  norm_num [one,norm] at e
  omega

end
end ACSP.Sp.Parameter.Depth
