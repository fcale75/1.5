import ACSP.SpectralSupport

/-!
# The parameter forced by a trace-zero eigenvector

Start in the smooth tower with the action of the trace-zero matrices.
The conclusion is nonvanishing of a localization at a toral character
whose three entries are distinct on a single principal unit at each place.
-/
namespace ACSP.Picard
open Matrix
open scoped Matrix

variable {G I : Type} {B F k V T Z : Type*} [Group G] [CommGroup B] [Field F] [Field k]
    [AddCommGroup V] [Module k V] [CommGroup T] [CommRing Z] [Module Z V]
    [TopologicalSpace G] [TopologicalSpace T]
    {P U : Subgroup G} {τ : T →* G} {K : Set G}

/-- The consequence of compatibility of the spectral action with
principal series. The map θ includes the unramified normalization. -/
def InductionCompatibility (ρ : G →* V ≃ₗ[k] V) (U : Subgroup G) (τ : T →* G) (K : Set G)
    (θ : (T →* kˣ) → Z →+* k) : Prop :=
  ∀ (x : V) (Q : SimpleQuotient ρ x)
    (A : Induced Q.σ U τ K (Q.N.mkQ (generator ρ x))), Q.central (θ A.χ)

variable {O : Subring F} {t q : ℕ} [Fact t.Prime] [NeZero (2 : ZMod t)]
    {π : O} {r : O →+* ZMod t} {ψ : F → kˣ} {ψ₀ : ZMod t → kˣ}
    {D : Blocks P (π^(q+1)) I (Fin 3) B} {δ : I → Fin 3 → ZMod t → T}
    [TopologicalSpace F] [IsTopologicalRing F] [CompactSpace O]
    [IsTopologicalGroup P] [CompactSpace P] [TotallyDisconnectedSpace P]
    [Finite I] [IsAlgClosed k] {ρ : G →* V ≃ₗ[k] V} {v : V} {θ : (T →* kˣ) → Z →+* k}

theorem SplitData.toral_support (L : SplitData D U τ K δ) (H : Conductor π r ψ ψ₀)
    (val : ∀ z : F, z ∈ O ∨ z⁻¹ ∈ O)
    (orders : ∀ N : OpenNormalSubgroup P,
      (Nat.card (P ⧸ N.toOpenSubgroup.toSubgroup) : k) ≠ 0)
    (sm : ∀ x, IsLocallyConstant (fun g => ρ g x))
    (compat : InductionCompatibility ρ U τ K θ)
    (nv : v ≠ 0) (given : D.TraceZero ψ₀ r ρ v) :
    ∃ χ : T →* kˣ, IsLocallyConstant χ ∧ DistinctOnUnits χ δ ∧
      Nontrivial (LocalizationAt (θ χ) V) := by
  obtain ⟨x,d,nx,reg,top⟩ := D.from_trace_zero H.red H.plus H.nt orders sm nv given
  obtain ⟨Q⟩ := exists_simple ρ x nx
  have h : D.Highest ψ₀ r Q.σ (Q.N.mkQ (generator ρ x)) d := fun i X =>
    Q.eigen _ _ (top i X)
  obtain ⟨A,_,distinct⟩ := L.regular_series H val orders (Q.smooth sm) Q.irreducible Q.nz reg h
  exact ⟨A.χ,A.lc,distinct,Q.nonzero_localization (compat _ _ A)⟩

end ACSP.Picard
