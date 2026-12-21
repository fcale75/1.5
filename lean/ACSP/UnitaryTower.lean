import ACSP.UnitaryCharacter

/-!
# Applying generic vanishing to the special unitary character

This is the assertion for a class already placed in the tower of
the similitude group at the indicated principal level.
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

variable [TopologicalSpace F] [IsTopologicalRing F] [CompactSpace O]
    [IsTopologicalGroup P] [CompactSpace P] [TotallyDisconnectedSpace P]
    [Fintype I] [IsAlgClosed k] [IsTopologicalGroup W]
    [∀ i, (N i).Normal] [∀ i, CompactSpace (N i)] [∀ i, TotallyDisconnectedSpace (N i)]

theorem SplitData.exclude_unitary (S : SplitData D U τ K δ) (H : Conductor (t:O) r ψ ψ₀)
    (val : ∀ z : F, z ∈ O ∨ z⁻¹ ∈ O)
    (orders : ∀ M : OpenNormalSubgroup P,
      (Nat.card (P ⧸ M.toOpenSubgroup.toSubgroup) : k) ≠ 0)
    (wild : ∀ i, ∀ M : OpenNormalSubgroup (N i),
      (Nat.card (N i ⧸ M.toOpenSubgroup.toSubgroup) : k) ≠ 0)
    (spec : Spectral ρ U τ K δ N α θ) (ht : (t:F) ≠ 0)
    (M : Depth.Level O I t (2*q) L) (full : FullSL M)
    {j : L →* G} (inc : Inclusion D M j)
    (deep : ∀ i X, ρ (D.block i ((t:O)^(q+1) • X)).val v = v)
    (eig : Frequency.Eigen (ρ.comp j) (M.character ht H.add H.trivial) v) : v = 0 :=
  S.exclusion H val orders wild spec (D.unitary_character M H ht full inc deep eig)

end ACSP.Picard
