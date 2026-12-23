import ACSP.DepthCoordinatesGlobal

/-! # Odd principal towers from the global coordinates or a rank bound -/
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

def OddNormalizer : Prop :=
  ∃ (s : (K)ˣ) (t : ℤ), Valued.v s.val = WithZero.exp (-t) ∧ t % 2 = 1 ∧
    Nonempty (D.Normalizer s)

def Formula (k : Type) [Field k] : Prop :=
  ∃ (a : ℕ) (b : ℕ → ℕ),
    (∀ j : ℕ, 0 < j → hOne v p D k j =
      a + ((Q₀)^j-1)/2*b (j%2) + ((Q₀)^(j-1)-1)/2*b ((j-1)%2)) ∧
    (OddNormalizer v D → b 0 = b 1 ∧ ∀ j : ℕ, 0 < j →
      hOne v p D k (j+1) = hOne v p D k j + (Q₀)^(j-1)*(hOne v p D k 2 - hOne v p D k 1))

include p in
theorem from_coordinates {J : Type} (m : Weil.Coordinates J (D.globalAction k) (A.action i)) :
    Formula v p D k := by
  have vis := visible_of_coordinates v A i D m
  by_cases h : OddNormalizer v D
  · obtain ⟨s,t,val,odd,⟨N⟩⟩ := h
    obtain ⟨E,e⟩ := D.intertwiner N k
    obtain ⟨T,tw⟩ := normalize (D.representation k) N.M N.mult E e
    obtain ⟨a,b,eq⟩ := equal_tower v A i p (D.representation k)
      (fun _ pos => (lattice_comparison v A p D pos).1) vis val odd T tw D.smooth
    have formula (j : ℕ) (pos : 0 < j) :=
      (lattice_comparison v A p D pos).2.trans (eq j pos)
    refine ⟨a,fun _ => b,fun j pos => ?_,fun _ =>
      ⟨rfl,recurrence (residue_odd v (I := I) A) _ formula⟩⟩
    rw [formula j pos,add_mul,add_assoc]
  obtain ⟨a,b,eq⟩ := lattice_counts v A i p D vis
  exact ⟨a,b,eq,fun n => (h n).elim⟩

end
end ACSP.Sp.Parameter.Depth

namespace ACSP.Sp.Parameter.Depth
open Kernel Levels Arithmetic
noncomputable section
variable {S G k : Type} [Group S] [Group G] [Field k] [TopologicalSpace G]
    [IsTopologicalGroup G]
    {δ : S →* G} {U : OpenSubgroup G} {W : Subgroup G}
variable {I P : Type} [Fintype I] [DecidableEq I] [NontriviallyNormedField P]
    {O : Subring P} {t : P}
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous Sp.symplectic_topology

def Tower.Central (D : Tower δ U I O) : Prop :=
  Centrality (Arithmetic.p δ U).ker (Arithmetic.p δ U) D.place.incl.range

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
    [Group.FG (Arithmetic.lattice δ U)] (D : Tower δ U (Fin 3) (v.adicCompletionIntegers F).toSubring)
local notation "Q₀" => Ideal.absNorm v.asIdeal ^ 3
variable [IsAlgClosed k]

include p in
theorem from_rank (ct : Continuous D.place.incl)
    (cent : D.Central)
    (rank : D.Low A) :
    Formula v p D k := by
  obtain ⟨J,⟨m⟩⟩ := global_coordinates A D (R).mem_or_inv_mem ct cent rank
  exact from_coordinates v A 0 p D m

end
end ACSP.Sp.Parameter.Depth
