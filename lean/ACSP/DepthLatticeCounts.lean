import ACSP.DepthComparison

/-! # The three constants for the cohomology of the discrete groups -/
namespace ACSP.Sp.Parameter.Depth
open Kernel Levels Arithmetic
noncomputable section
variable {S G k : Type} [Group S] [Group G] [Field k] [TopologicalSpace G]
    [IsTopologicalGroup G]
    {δ : S →* G} {U : OpenSubgroup G} {W : Subgroup G}
variable {I P : Type} [Fintype I] [DecidableEq I] [NontriviallyNormedField P]
    {O : Subring P} {t : P}
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous Sp.symplectic_topology

abbrev Tower.space (D : Tower δ U I O) (k : Type) [Field k] := V D.localMap.ker k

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
theorem generator_mem : π.val ∈ (R).toSubring := by
  change Valued.v π.val ≤ 1
  rw [p,← WithZero.exp_zero (M := ℤ),WithZero.exp_le_exp]
  decide

def hOne (k : Type) [Field k] (j : ℕ) :=
  finrank k (Cohom (D.gamma (generator_mem v p) j) k)

include A p in
theorem lattice_comparison {j : ℕ} (pos : 0 < j) :
    FiniteDimensional k (fixedSpace (R).toSubring (π.val^j) (D.representation k)) ∧
    hOne v p D k j = finrank k (fixedSpace (R).toSubring (π.val^j) (D.representation k)) := by
  have := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  have := Finite.of_equiv _ (LocalHamilton.residueEquiv v).toEquiv
  let _ := Fintype.ofFinite (ResidueField (R))
  obtain ⟨r,cp,n,pr,card⟩ := FiniteField.card' (ResidueField (R))
  have ne : r ≠ 2 := by
    rw [← ringChar.eq (ResidueField (R)) r]
    exact Gauss.Reduction.odd (O := (R).toSubring) (residue (R)) A
  have unit : (r:k) ≠ 0 := fun e =>
    ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_two pr).mp
      ((CharP.cast_eq_zero_iff k 2 r).mp e)).symm
  have lt : Valued.v π.val < 1 := by
    rw [p,← WithZero.exp_zero (M := ℤ),WithZero.exp_lt_exp]
    decide
  let a : R := ⟨π.val,lt.le⟩
  have dvd : a ∣ (r : R) := by
    rw [(adicCompletionIntegers.integers F v).dvd_iff_le]
    change Valued.v (r : R).val ≤ Valued.v π.val
    rw [p]
    have mem : (r : R) ∈ maximalIdeal (R) := by
      rw [← residue_eq_zero_iff,map_natCast,CharP.cast_eq_zero]
    simpa using (LocalHamilton.power v (r : R) 1).mp (by simpa using mem)
  have e := D.comparison (generator_mem v p) (Valued.toNormedField.norm_lt_one_iff.mpr lt)
    dvd unit pos
  have := D.finite (k := k) (generator_mem v p) j
  exact ⟨Module.Finite.of_surjective e.toLinearMap e.surjective,e.finrank_eq⟩

variable (vis : Visible v A i (D.representation k))

include p vis in
theorem lattice_counts :
    ∃ (a : ℕ) (b : ℕ → ℕ), ∀ j : ℕ, 0 < j →
      hOne v p D k j =
        a + ((Q₀)^j-1)/2*b (j%2) + ((Q₀)^(j-1)-1)/2*b ((j-1)%2) := by
  obtain ⟨a,b,e⟩ := smooth_tower v A i p (D.representation k) D.smooth
    (fun _ pos => (lattice_comparison v A p D pos).1) vis
  exact ⟨a,b,fun j pos => (lattice_comparison v A p D pos).2.trans (e j pos)⟩

include p vis in
theorem lattice_recursion {s : (K)ˣ} {t : ℤ} (val : Valued.v s.val = WithZero.exp (-t))
    (odd : t % 2 = 1) (M : Vec I K ≃ₗ[K] Vec I K)
    (mult : ∀ x y, form (M x) (M y) = s.val * form x y)
    (E : D.space k ≃ₗ[k] D.space k)
    (conj : ∀ g h : GroupSp I K, (∀ x, M (act g x) = act h (M x)) →
      ∀ y, E (D.representation k g y) = D.representation k h (E y)) :
    ∀ j : ℕ, 0 < j → hOne v p D k (j+1) =
      hOne v p D k j + (Q₀)^(j-1)*(hOne v p D k 2 - hOne v p D k 1) := by
  have e := similitude_recursion v A i p (D.representation k)
    (fun _ pos => (lattice_comparison v A p D pos).1) vis val odd D.smooth M mult E conj
  intro j pos
  rw [(lattice_comparison v A p D (Nat.succ_pos j)).2,(lattice_comparison v A p D pos).2,
    (lattice_comparison v A p D (j := 2) (by decide)).2,
    (lattice_comparison v A p D (j := 1) (by decide)).2]
  exact e j pos

end
end ACSP.Sp.Parameter.Depth
