import ACSP.DepthOddCounts
import ACSP.ReplaceFactor
import ACSP.KernelAllLevels

/-! # Holding the subgroup away from one place fixed -/
namespace ACSP.Sp.Parameter.Depth
open Kernel Levels Arithmetic
noncomputable section
variable {S G k : Type} [Group S] [Group G] [Field k] [TopologicalSpace G]
    [IsTopologicalGroup G]
    {δ : S →* G} {U : OpenSubgroup G} {W : Subgroup G}
variable {I P : Type} [Fintype I] [DecidableEq I] [NontriviallyNormedField P]
    {O : Subring P} {t : P}
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous Sp.symplectic_topology
variable [ProperSpace P] (H : Detection.Factor (GroupSp I P) G)
    (inc : Continuous H.incl) (pr : Continuous H.proj) (int : Integral O)
    (V₀ : OpenSubgroup G) (cp : IsCompact (V₀ : Set G)) (dense : DenseRange δ)

def initial := H.replaceFactor (integralLevel O I int.isOpen) V₀ inc pr

def atPlace : Tower δ (initial H inc pr int V₀) I O where
  dense := dense
  compact := H.compact_replace inc pr _ _ (integralLevel_compact O int.isOpen int.compact) cp
  int := int
  place := H
  cont := pr
  B := OpenSubgroup.comap H.outside (continuous_id.mul (inc.comp pr).inv) V₀
  whole g := by
    change H.outside (H.incl g) ∈ V₀
    rw [H.outside_incl]
    exact V₀.one_mem
  initial _ := and_comm

theorem atPlace_member {π : Pˣ} (mem : π.val ∈ O) (j : ℕ) (x : S) :
    x ∈ (atPlace H inc pr int V₀ cp dense).gamma mem j ↔
      H.outside (δ x) ∈ V₀ ∧ Principal O (π.val^j) (H.proj (δ x)) := Iff.rfl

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
theorem from_generated (gen : Arithmetic.Generated δ) (ct : Continuous D.place.incl)
    (cent : D.Central) (rank : D.Low A) : Formula v p D k := by
  have := Arithmetic.Generated.fg δ U D.compact gen
  exact from_rank v A p D ct cent rank

end
end ACSP.Sp.Parameter.Depth
