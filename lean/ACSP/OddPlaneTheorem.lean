import ACSP.PlaneCharacters
import ACSP.DefiniteNorm

/-!
# Conditional form of Theorem B for a quaternionic plane with odd ramification

The hypotheses below concern the arithmetic completions, local
centrality, local Weil models, the definite quotient and the
unitary towers. They are uniform in the auxiliary primes. Neither
character invariance nor the existence of a detecting restriction
is an input.
-/
namespace ACSP.OddDivision
open Hermitian Hermitian.QuaternionModel Matrix Detection Sp Picard Kernel Depth Topology Filter
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section

variable {F D K A G T : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] [Field K] [NormedDivisionRing A] [StarRing A] [Algebra K A]
    [Group G] [TopologicalSpace G] [Group T] [TopologicalSpace T]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ} {r : Ramified B K A}
    {t ℓ : ℕ} [Fact t.Prime] [Fact ℓ.Prime]
    {v : (F →ₐ[ℚ] ℚ_[t]) → Place B ℚ_[t]} {f : PlaneFactors r d v G T}

variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    {p : E →* G} {j : (B.hermitian d).group →* E} [CharZero D]
    {m n : ℕ} [Fact m.Prime] [Fact n.Prime]

open Auxiliary

structure PlaneInputs (r : Ramified B K A) (p : E →* G) (j : (B.hermitian d).group →* E)
    (T : Type) [Group T] [TopologicalSpace T]
    (v : (F →ₐ[ℚ] ℚ_[t]) → Place B ℚ_[t]) (w : Place B ℚ_[m]) (x : Place B ℚ_[n])
    (params : Parameters (Coeff ℓ) t) where
  factors : PlaneFactors r d v G T
  first : AuxiliaryFactor p j w
  second : AuxiliaryFactor p j x
  rational : ∀ i g, (factors.split i).proj (p (j g)) = (v i).rational d g
  away : ∀ i g, (factors.split i).proj (first.incl g) = 1
  awayR : ∀ g, factors.div.proj (first.incl g) = 1
  central : ∀ i, Centrality p.ker p (factors.split i).incl.range
  centralR : Centrality p.ker p factors.div.incl.range
  models : LocalModels ℓ params
  definite : DefiniteInput factors models
  coordinate : CoordinateInput factors second definite.Δ
  unitary : UnitaryInput factors.atSplit second ℓ

/-- The auxiliary primes can be required to avoid any fixed finite set. -/
def Arithmetic (r : Ramified B K A) (p : E →* G) (j : (B.hermitian d).group →* E)
    (T : Type) [Group T] [TopologicalSpace T] : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime], ∃ bound : ℕ, ∀ (t m n : ℕ) [Fact t.Prime] [Fact m.Prime]
    [Fact n.Prime], max r.p bound < t → 3 < t → ℓ ≠ t → t < m → m < n →
    SplitAt F t → SplitAt F m → SplitAt F n →
    ∀ (v : (F →ₐ[ℚ] ℚ_[t]) → Place B ℚ_[t]), (∀ σ, (v σ).σ = σ.toRingHom) →
    ∀ (w : Place B ℚ_[m]) (x : Place B ℚ_[n]) (params : Parameters (Coeff ℓ) t),
      Nonempty (PlaneInputs r p j T v w x params)

omit [CharZero D] in
theorem further_place (B : QuaternionModel F D) (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) :
    ∃ (q : ℕ) (_ : Fact q.Prime), n < q ∧ SplitAt F q ∧ Nonempty (Place B ℚ_[q]) := by
  obtain ⟨q,prime,gt,_,_,s,_,v,_⟩ := B.places ℓ n
  obtain ⟨σ⟩ : Nonempty (F →ₐ[ℚ] ℚ_[q]) :=
    Fintype.card_pos_iff.mp (by rw [s.count]; exact Module.finrank_pos)
  exact ⟨q,prime,gt,s,⟨v σ⟩⟩

variable [CharZero K] [CharZero A] [IsUltrametricDist A] [NormedStarGroup A]
    [IsTopologicalGroup G] [TotallyDisconnectedSpace E] [T2Space E] [CompactSpace p.ker]
    [Group.IsPerfect (r.group d)] [IsSimpleGroup (r.group d ⧸ Subgroup.center (r.group d))]
    (h₁ : d 1 = 1) (h₂ : d 2 = 1) (definite : B.definite) (norm : B.NormTheorem)
    (input : Arithmetic r p j T)
    (onto : Function.Surjective p) (op : IsOpenMap p) (proper : IsProperMap p)
    (dense : DenseRange j) (U : Subgroup G) (cp : IsCompact (U : Set G))
    (small : (U : Set G) ∈ 𝓝 1)

include h₁ h₂ definite norm input onto op proper dense cp small in
theorem Arithmetic.vanish (ℓ : ℕ) [Fact ℓ.Prime] :
    ∀ y : X E p.ker (Coeff ℓ), y = 0 := by
  obtain ⟨bound,arith⟩ := input ℓ
  obtain ⟨t,pt,gt,large,ne,s,⟨params⟩,v,hv⟩ := B.places ℓ (max r.p bound)
  obtain ⟨m,pm,tm,sm,⟨w⟩⟩ := further_place B ℓ t
  obtain ⟨n,pn,mn,sn,⟨x⟩⟩ := further_place B ℓ m
  obtain ⟨a⟩ := arith t m n gt large ne tm mn s sm sn v hv w x params
  exact plane_characters h₁ h₂ (B.sum_norms definite norm) large ne onto op proper dense U cp small a.first a.second
    a.away a.awayR a.central a.centralR a.definite a.coordinate a.unitary

include h₁ h₂ definite norm input onto op proper dense cp small in
theorem plane_abelianization [NonarchimedeanGroup p.ker] [Group.IsPerfect (B.hermitian d).group]
    (κ : p.ker →* Multiplicative (ZMod 2)) (ck : Continuous κ)
    (surj : Function.Surjective κ) (met : Metaplectic E κ) :
    ∃ e : Ab p.ker ≃ₜ+ ZMod 2, ∀ a : p.ker, e (Additive.ofMul (Kernel.q p.ker a)) = (κ a).toAdd := by
  apply iso_of_vanishing j dense κ ck surj met
  intro ℓ prime
  have : Fact ℓ.Prime := ⟨prime⟩
  exact ⟨Coeff ℓ,inferInstance,inferInstance,input.vanish h₁ h₂ definite norm onto op proper dense U cp small ℓ⟩

end
end ACSP.OddDivision
