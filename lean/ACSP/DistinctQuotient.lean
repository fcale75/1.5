import ACSP.UnitaryTower

/-! # The only principal series needed in the component argument

A nonzero vector of the prescribed special unitary type produces
a cyclic submodule with an irreducible quotient in a principal series.
In each factor the three inducing characters take distinct values
on a single unit. Excluding these quotients suffices.
-/
namespace ACSP.Picard

variable {G I W : Type} {B F k V T Z L : Type*} [Group L] [TopologicalSpace L] [Group G] [CommGroup B] [Field F] [Field k]
    [AddCommGroup V] [Module k V] [CommGroup T] [CommRing Z] [Module Z V]
    [TopologicalSpace G] [TopologicalSpace T] [Group W] [TopologicalSpace W]
    {P U : Subgroup G} {τ : T →* G} {K : Set G}
    {O : Subring F} {t q : ℕ} [Fact t.Prime] [NeZero (2 : ZMod t)]
    {r : O →+* ZMod t} {ψ : F → kˣ} {ψ₀ : ZMod t → kˣ}
    {D : Blocks P ((t:O)^(q+1)) I (Fin 3) B} {δ : I → Fin 3 → ZMod t → T}
    {ρ : G →* V ≃ₗ[k] V} {v : V} {θ : (T →* kˣ) → Z →+* k}
    {N : I → Subgroup W} {α : (T →* kˣ) → I → Fin 3 → W →* kˣ}


structure NoDistinct (ρ : G →* V ≃ₗ[k] V) (U : Subgroup G) (τ : T →* G) (K : Set G)
    (δ : I → Fin 3 → ZMod t → T) : Prop where
  smooth : ∀ x, IsLocallyConstant (fun g => ρ g x)
  excludes : ∀ x (Q : SimpleQuotient ρ x)
    (A : Induced Q.σ U τ K (Q.N.mkQ (generator ρ x))), ¬ DistinctOnUnits A.χ δ

variable [TopologicalSpace F] [IsTopologicalRing F] [CompactSpace O]
    [IsTopologicalGroup P] [CompactSpace P] [TotallyDisconnectedSpace P]
    [Fintype I] [IsAlgClosed k]

theorem SplitData.exclude_from_quotients (S : SplitData D U τ K δ) (H : Conductor (t:O) r ψ ψ₀)
    (val : ∀ z : F, z ∈ O ∨ z⁻¹ ∈ O)
    (orders : ∀ M : OpenNormalSubgroup P,
      (Nat.card (P ⧸ M.toOpenSubgroup.toSubgroup) : k) ≠ 0)
    (spec : NoDistinct ρ U τ K δ) (ht : (t:F) ≠ 0)
    (M : Depth.Level O I t (2*q) L) (full : FullSL M)
    {j : L →* G} (inc : Inclusion D M j)
    (deep : ∀ i X, ρ (D.block i ((t:O)^(q+1) • X)).val v = v)
    (eig : Frequency.Eigen (ρ.comp j) (M.character ht H.add H.trivial) v) : v = 0 := by
  by_contra nv
  have given := D.unitary_character M H ht full inc deep eig
  obtain ⟨x,d,nx,reg,top⟩ :=
    D.from_trace_zero H.red H.plus H.nt orders spec.smooth nv given
  obtain ⟨Q⟩ := exists_simple ρ x nx
  have h : D.Highest ψ₀ r Q.σ (Q.N.mkQ (generator ρ x)) d :=
    fun i X => Q.eigen _ _ (top i X)
  obtain ⟨A,_,dist⟩ := S.regular_series H val orders
    (Q.smooth spec.smooth) Q.irreducible Q.nz reg h
  exact spec.excludes x Q A dist

variable [IsTopologicalGroup W]
    [∀ i, (N i).Normal] [∀ i, CompactSpace (N i)] [∀ i, TotallyDisconnectedSpace (N i)]

omit [NeZero (2 : ZMod t)] [Fintype I] [IsAlgClosed k] in
theorem Spectral.no_distinct (spec : Spectral ρ U τ K δ N α θ)
    (wild : ∀ i, ∀ M : OpenNormalSubgroup (N i),
      (Nat.card (N i ⧸ M.toOpenSubgroup.toSubgroup) : k) ≠ 0) :
    NoDistinct ρ U τ K δ := by
  refine ⟨spec.smooth,?_⟩
  intro x Q A dist
  have gen := ramified_generic_of_distinct wild spec.reciprocity A.lc dist
  obtain ⟨u,v,ne⟩ := Q.nonzero_localization (spec.induction x Q A)
  exact ne ((spec.vanishing A.χ A.lc gen).elim u v)

end ACSP.Picard
