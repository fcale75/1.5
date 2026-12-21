import ACSP.UnitaryCompletion
import ACSP.DefiniteProduct

/-!
# Theorem B for the plane, conditional on the remaining arithmetic inputs

Use the arithmetic completions of the two actual rational subgroups.
The hypotheses no longer include the maps between completions or any
auxiliary topological groups for those restrictions.
-/
namespace ACSP.Arithmetic
open Topology Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
noncomputable section
variable {F D K A G T : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] [Field K] [NormedDivisionRing A] [StarRing A] [Algebra K A]
    [Group G] [TopologicalSpace G] [Group T] [TopologicalSpace T]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ} {r : Ramified B K A}
    {t n : ℕ} [Fact t.Prime] [Fact n.Prime]
    {v : (F →ₐ[ℚ] ℚ_[t]) → Place B ℚ_[t]} {f : PlaneFactors r d v G T}
    {x : Place B ℚ_[n]} [IsTopologicalGroup G] [TotallyDisconnectedSpace G] [T2Space G]
    {ρ : (B.hermitian d).group →* G} {U : OpenSubgroup G} (cp : IsCompact (U : Set G))
    {m ℓ : ℕ} [Fact m.Prime] [Fact ℓ.Prime]
open Auxiliary Kernel
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous

structure AdelicInputs (r : Ramified B K A) (ρ : (B.hermitian d).group →* G)
    (U : OpenSubgroup G) (T : Type) [Group T] [TopologicalSpace T]
    (v : (F →ₐ[ℚ] ℚ_[t]) → Place B ℚ_[t]) (w : Place B ℚ_[m]) (x : Place B ℚ_[n])
    (ℓ : ℕ) [Fact ℓ.Prime] where
  factors : PlaneFactors r d v G T
  first : AuxiliaryFactor (p ρ U) (j ρ U) w
  second : AuxiliaryFactor (p ρ U) (j ρ U) x
  rational : ∀ i g, (factors.split i).proj (ρ g) = (v i).rational d g
  away : ∀ i g, (factors.split i).proj (first.incl g) = 1
  awayR : ∀ g, factors.div.proj (first.incl g) = 1
  central : ∀ i, Centrality (p ρ U).ker (p ρ U) (factors.split i).incl.range
  centralR : Centrality (p ρ U).ker (p ρ U) factors.div.incl.range
  definite : DefiniteProduct factors
  coordinate : CoordinateData factors second (definite.points.rational definite.E).range
  unitary : UnitaryData factors.atSplit second ℓ

def AdelicHypotheses (r : Ramified B K A) (ρ : (B.hermitian d).group →* G)
    (U : OpenSubgroup G) (T : Type) [Group T] [TopologicalSpace T] : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime], ∃ bound : ℕ, ∀ (t m n : ℕ) [Fact t.Prime] [Fact m.Prime]
    [Fact n.Prime], max r.p bound < t → 3 < t → ℓ ≠ t → t < m → m < n →
    SplitAt F t → SplitAt F m → SplitAt F n →
    ∀ (v : (F →ₐ[ℚ] ℚ_[t]) → Place B ℚ_[t]), (∀ σ, (v σ).σ = σ.toRingHom) →
    ∀ (w : Place B ℚ_[m]) (x : Place B ℚ_[n]),
      Nonempty (AdelicInputs r ρ U T v w x ℓ)

set_option maxHeartbeats 1000000 in
include cp in
theorem AdelicHypotheses.restrictions [IsUltrametricDist A]
    (hd : B.definite) (norm : B.NormTheorem) (data : AdelicHypotheses r ρ U T) :
    OddDivision.Arithmetic r (p ρ U) (j ρ U) T := by
  intro ℓ hℓ
  obtain ⟨bound,aux⟩ := data ℓ
  refine ⟨bound,?_⟩
  intro t m n pt pm pn gt large ne tm mn st sm sn v hv w x params
  obtain ⟨a⟩ := aux t m n gt large ne tm mn st sm sn v hv w x
  have coordinate := a.coordinate
  rw [a.definite.rational] at coordinate
  exact ⟨⟨a.factors,a.first,a.second,a.rational,a.away,a.awayR,a.central,a.centralR,
    (WeilInput.canonical params large).models,
    a.definite.arithmetic.input hd norm (WeilInput.canonical params large) large,
    coordinate.input cp,a.unitary.input cp ne⟩⟩

variable [CharZero D] [CharZero K] [CharZero A] [IsUltrametricDist A] [NormedStarGroup A]
    [Group.IsPerfect (r.group d)] [IsSimpleGroup (r.group d ⧸ Subgroup.center (r.group d))]
    [Group.IsPerfect (B.hermitian d).group]

set_option maxHeartbeats 900000 in
theorem odd_adelic_plane (ρ : (B.hermitian d).group →* G)
    (U : OpenSubgroup G) (cp : IsCompact (U : Set G)) (dense : DenseRange ρ)
    (h₁ : d 1 = 1) (h₂ : d 2 = 1) (definite : B.definite) (norm : B.NormTheorem)
    (input : AdelicHypotheses r ρ U T)
    (κ : (p ρ U).ker →* Multiplicative (ZMod 2)) (ck : Continuous κ)
    (surj : Function.Surjective κ) (met : Metaplectic (GroupOf ρ U) κ) :
    ∃ e : Ab (congruence ρ U cp).ker ≃ₜ+ ZMod 2, ∀ a : (congruence ρ U cp).ker,
      e (Additive.ofMul (Kernel.q _ a)) = (κ (kernelEquiv ρ U cp a)).toAdd := by
  exact odd_plane ρ U cp dense h₁ h₂ definite norm (input.restrictions cp definite norm) κ ck surj met

end
end ACSP.Arithmetic
