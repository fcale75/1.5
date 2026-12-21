import ACSP.WildParameter

/-!
# Exclusion in the degree-one tower, conditional on spectral comparison

The induction and reciprocity inputs identify the parameter on the
simple quotient. The vanishing input concerns localization at generic
toral parameters, without reference to the original trace-zero vector.
-/
namespace ACSP.Picard

variable {G I W : Type} {B F k V T Z : Type*} [Group G] [CommGroup B] [Field F] [Field k]
    [AddCommGroup V] [Module k V] [CommGroup T] [CommRing Z] [Module Z V]
    [TopologicalSpace G] [TopologicalSpace T] [Group W] [TopologicalSpace W]
    {P U : Subgroup G} {τ : T →* G} {K : Set G}
    {O : Subring F} {t q : ℕ} [Fact t.Prime] [NeZero (2 : ZMod t)]
    {π : O} {r : O →+* ZMod t} {ψ : F → kˣ} {ψ₀ : ZMod t → kˣ}
    {D : Blocks P (π^(q+1)) I (Fin 3) B} {δ : I → Fin 3 → ZMod t → T}
    {ρ : G →* V ≃ₗ[k] V} {v : V} {θ : (T →* kˣ) → Z →+* k}
    {N : I → Subgroup W} {α : (T →* kˣ) → I → Fin 3 → W →* kˣ}

structure Spectral (ρ : G →* V ≃ₗ[k] V) (U : Subgroup G) (τ : T →* G) (K : Set G)
    (δ : I → Fin 3 → ZMod t → T) (N : I → Subgroup W) (α : (T →* kˣ) → I → Fin 3 → W →* kˣ)
    (θ : (T →* kˣ) → Z →+* k) : Prop where
  smooth : ∀ x, IsLocallyConstant (fun g => ρ g x)
  induction : InductionCompatibility ρ U τ K θ
  reciprocity : Reciprocity N δ α
  vanishing : ∀ χ : T →* kˣ, IsLocallyConstant χ → RamifiedGeneric N (α χ) →
    Subsingleton (LocalizationAt (θ χ) V)

variable [TopologicalSpace F] [IsTopologicalRing F] [CompactSpace O]
    [IsTopologicalGroup P] [CompactSpace P] [TotallyDisconnectedSpace P]
    [Finite I] [IsAlgClosed k] [IsTopologicalGroup W]
    [∀ i, (N i).Normal] [∀ i, CompactSpace (N i)] [∀ i, TotallyDisconnectedSpace (N i)]

theorem SplitData.exclusion (L : SplitData D U τ K δ) (H : Conductor π r ψ ψ₀)
    (val : ∀ z : F, z ∈ O ∨ z⁻¹ ∈ O)
    (orders : ∀ M : OpenNormalSubgroup P,
      (Nat.card (P ⧸ M.toOpenSubgroup.toSubgroup) : k) ≠ 0)
    (wild : ∀ i, ∀ M : OpenNormalSubgroup (N i),
      (Nat.card (N i ⧸ M.toOpenSubgroup.toSubgroup) : k) ≠ 0)
    (spec : Spectral ρ U τ K δ N α θ) (given : D.TraceZero ψ₀ r ρ v) : v = 0 := by
  by_contra nv
  obtain ⟨χ,lc,distinct,ne⟩ :=
    L.toral_support H val orders spec.smooth spec.induction nv given
  have generic := ramified_generic_of_distinct wild spec.reciprocity lc distinct
  obtain ⟨x,y,nxy⟩ := ne
  exact nxy ((spec.vanishing χ lc generic).elim x y)

end ACSP.Picard
