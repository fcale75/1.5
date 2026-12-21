import ACSP.RankToBall

/-! The rank argument and the extraction of one function on a set of positive density. -/
namespace ACSP.Sp.Line
open Balls Jacobi Matrix Filter Topology OddDivision Detection ClassSet
noncomputable section
variable {k G V H T F I C A L Q W Y Z : Type} [Field k] [Group G] [TopologicalSpace G]
    [AddCommGroup V] [Module k V] [AddCommGroup H] [Module k H] [Group T] [TopologicalSpace T]
    [Field F] [CharZero F] [TopologicalSpace F] [IsTopologicalRing F] [T2Space F]
    [ContinuousInv₀ F] [LocallyCompactSpace F] [TotallyDisconnectedSpace F]
    [Fintype I] [Finite C] [CharP k 2] [IsAlgClosed k]
    [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [Group L] [TopologicalSpace L]
    [AddCommGroup W] [Module k W] [AddCommGroup Y] [Module k Y]
    [AddCommGroup Z] [Module F Z] [TopologicalSpace Z] [Nontrivial Z] [LocallyCompactSpace Z]
    [T2Space Z] [TotallyDisconnectedSpace Z] [ContinuousNeg Z] [NeBot (𝓝[≠] (0 : F × Z))]
    {ρ : G →* V ≃ₗ[k] V} {res : V →ₗ[k] H} {τ : T →* G} {Δ : Subgroup T}
    {φ : F → kˣ} {c : C → F}
    {J : Type} {P : J → Type} [∀ r, NontriviallyNormedField (P r)] [∀ r, CharZero (P r)]
    [∀ r, ProperSpace (P r)] [∀ r, CompleteSpace (P r)] [∀ r, TotallyDisconnectedSpace (P r)]
    {C₀ : Counting J}

set_option maxHeartbeats 600000 in
theorem common_ball (d : CharacterData φ) (p : ℕ) (pf : (p:F) ≠ 0) (pk : (p:k) ≠ 0)
    (lim : Tendsto (fun m : ℕ => (p:F)^m) atTop (𝓝 0))
    (B : Factors F G I) (D : I → Factor (GroupSp (Fin 3) F) G)
    (incl : ∀ l, (D l).incl = B.j l) (ct : ∀ l, Continuous (D l).incl)
    (cd : ∀ l, Continuous (D l).part)
    (fixed : ∀ l v, (∀ g, ρ ((D l).incl g) v = v) → v = 0)
    (exclude : let _ := d.compact
               Shear.Exclusion ρ (B.coordinates d.add (integral_units d.O p lim)))
    (nz : ∀ j, c j ≠ 0) (reps : ∀ b : F, b ≠ 0 → ∃ j s, s ≠ 0 ∧ b = c j * s^2)
    (U : ∀ j, SliceModel φ 0 1 (c j) A L Q W) (origin : ∀ j, (U j).AtOrigin)
    (π : I → SL F →* GroupSp (Fin 3) F) (axis : ∀ l, ActsOnPair 2 (π l))
    (i : I → SL F →* T) (first : ∀ l g, (D l).incl (π l g) = τ (i l g))
    (models : ∀ l, PlaneModels φ c (π l) Y Z)
    (sm : ∀ x, IsLocallyConstant (fun g => ρ g x)) (cont : Continuous τ)
    (rat : ∀ δ ∈ Δ, ∀ x, res (ρ (τ δ) x) = res x) (cp : CompactClasses Δ)
    (E : ∀ r, Factor (GroupSp (Fin 3) (P r)) G)
    (ce : ∀ r, Continuous (E r).part) (ei : ∀ r, Continuous (E r).incl)
    (de : ∀ l r h, (D l).proj ((E r).incl h) = 1) (ed : ∀ l r g, (E r).proj ((D l).incl g) = 1)
    (L₀ : ∀ r, Local k T (P r)) (second : ∀ r g, (E r).incl ((L₀ r).a g) = τ ((L₀ r).i g))
    (near : ∀ l r, Near (D l) (E r) ρ res)
    (tests : ∀ l r, SplitTests Δ (i l) (L₀ r).i (L₀ r).ψ (models l).Ω)
    (many : C₀.Positive Set.univ) (σ : ∀ r, GroupSp (Fin 2) (P r) →* H ≃ₗ[k] H)
    (fixed₂ : ∀ r x, (∀ g, ρ ((E r).incl g) x = x) → x = 0)
    (comm : ∀ r y g, Commute (τ y) ((E r).incl (extendPair 2 (P r) g)))
    (eq : ∀ r g y, res (ρ ((E r).incl (extendPair 2 (P r) g)) y) = σ r g (res y))
    (perp : ∀ r x, (∀ g, σ r g x = x) → x = 0)
    (sph : ∀ x, ∀ᶠ r in cofinite, AxisFixed (L₀ r).d.O (L₀ r).a (ρ.comp (E r).incl) x)
    {v : V} (nv : v ≠ 0) : HasBall C₀ L₀ Δ := by
  let _ := infinite_of_positive many
  obtain ⟨l,M,stable,x,ne,fin,_,rank⟩ :=
    common d p pf pk lim B D incl ct cd fixed exclude nz reps U origin π axis i first models
      sm cont rat cp E ce ei de ed (fun r => (L₀ r).a) (fun r => (L₀ r).axis)
      (fun r => (L₀ r).i) second near (fun r => (L₀ r).d) (fun r => (L₀ r).m)
      (fun r => (L₀ r).nonzero) (fun r => (L₀ r).lim) tests nv
  exact family_ball (τ := τ) (ρ := ρ) (res := res) many L₀ E ei σ sm cont rat fixed₂
    second comm eq perp sph stable x ne fin rank

end
end ACSP.Sp.Line
