import ACSP.SecondUnary
import ACSP.PlaneKernel

/-!
# Restriction on a single stable subspace at two split places

After choosing the first place keep the entire subspace fixed.
The detecting translate has both local components removed. Thus
the same subspace is used at every second place.
-/
namespace ACSP.Sp.Line
open Axis Weil OddDivision Detection Matrix Filter Topology
noncomputable section

variable {F P G T V H k : Type} [Field k] [Field F] [Field P]
    [Group G] [Group T] [AddCommGroup V] [Module k V] [AddCommGroup H] [Module k H]
    {ρ : G →* V ≃ₗ[k] V} {τ : T →* G} {i : SL F →* T}
    {π : SL F →* GroupSp (Fin 3) F} {ι : SL P →* GroupSp (Fin 3) P}
    {D : Factor (GroupSp (Fin 3) F) G} {E : Factor (GroupSp (Fin 3) P) G}
    {M : Submodule k V} {res : V →ₗ[k] H}

def Near [TopologicalSpace G] (D : Factor (GroupSp (Fin 3) F) G)
    (E : Factor (GroupSp (Fin 3) P) G) (ρ : G →* V ≃ₗ[k] V) (res : V →ₗ[k] H) : Prop :=
  ∀ x, x ≠ 0 → ∀ U : OpenSubgroup G,
    (∀ g, D.proj g = 1 → E.proj g = 1 → g ∈ U) → ∃ g ∈ U, res (ρ g x) ≠ 0

theorem detect_two [TopologicalSpace G] (stable : ∀ g x, x ∈ M → ρ g x ∈ M)
    (sm : ∀ x, IsLocallyConstant (fun g => ρ g x))
    (cd : Continuous (D.incl.comp D.proj)) (ce : Continuous (E.incl.comp E.proj))
    (de : ∀ r, D.proj (E.incl r) = 1) (ed : ∀ l, E.proj (D.incl l) = 1)
    (first : ∀ g, D.incl (π g) = τ (i g)) (near : Near D E ρ res) :
    let μ := Shear.restrict ρ M stable
    DetectTwo (μ.comp τ) i (μ.comp E.incl) (res.comp M.subtype) := by
  intro μ x nx
  obtain ⟨b,hb,hb',seen⟩ := remove_two ρ sm D E cd ce de ed res x.val
    (near x.val (fun h => nx (Subtype.ext h)))
  refine ⟨(μ b).toLinearMap,?_,?_,seen⟩
  · intro g y
    change μ b (μ (τ (i g)) y) = μ (τ (i g)) (μ b y)
    rw [← first,← LinearEquiv.mul_apply,(Commute.map (hb _) μ).eq,LinearEquiv.mul_apply]
  · intro g y
    change μ b (μ (E.incl g) y) = μ (E.incl g) (μ b y)
    rw [← LinearEquiv.mul_apply,(Commute.map (hb' _) μ).eq,LinearEquiv.mul_apply]

section Propagation
variable [TopologicalSpace G] [TopologicalSpace T] [TopologicalSpace P]
    [IsTopologicalRing P] [T2Space P] [NeZero (2:P)] {C Y : Type}
    [AddCommGroup Y] [Module k Y] {ψ : P → kˣ} {Δ : Subgroup T} {j : SL P →* T}
    {Ω : C → SL F →* Y ≃ₗ[k] Y}

theorem propagate (stable : ∀ g x, x ∈ M → ρ g x ∈ M)
    (sm : ∀ x, IsLocallyConstant (fun g => ρ g x))
    (cd : Continuous (D.incl.comp D.proj)) (ce : Continuous (E.incl.comp E.proj))
    (de : ∀ r, D.proj (E.incl r) = 1) (ed : ∀ l, E.proj (D.incl l) = 1)
    (first : ∀ g, D.incl (π g) = τ (i g)) (near : Near D E ρ res)
    (second : ∀ g, E.incl (ι g) = τ (j g)) (axis : ActsOnPair 2 ι)
    (ct : Continuous τ) (incl : Continuous E.incl)
    (rat : ∀ δ ∈ Δ, ∀ x, res (ρ (τ δ) x) = res x)
    (d : CharacterData ψ) (t : ℕ) (tk : (t:k) ≠ 0)
    (lim : Tendsto (fun n : ℕ => (t:P)^n) atTop (𝓝 0))
    (models : ContainsUnary ((Shear.restrict ρ M stable).comp D.incl)
      ((Shear.restrict ρ M stable).comp τ) i Ω)
    (tests : SplitTests Δ i j ψ Ω) :
    ∀ x X, X.IsSymm → freq d.add ((Shear.restrict ρ M stable).comp E.incl) X x →
      X.rank ≤ 1 := by
  let μ := Shear.restrict ρ M stable
  have det := detect_two stable sm cd ce de ed first near
  exact second_rank models det (smooth_restriction stable τ (fun y => (sm y).comp_continuous ct))
    (fun δ h y => rat δ h y.val) (fun g h => (D.apart g _ (de h)).map μ)
    (fun g => congrArg μ (second g)) axis
    (smooth_restriction stable E.incl (fun y => (sm y).comp_continuous incl)) d.add d.lc
    t tk lim tests

end Propagation

variable {C Y Z : Type} [TopologicalSpace F] [IsTopologicalRing F] [NeZero (2:F)]
    [LocallyCompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] [ContinuousInv₀ F]
    [CharP k 2] [IsAlgClosed k] [Finite C]
    [AddCommGroup Y] [Module k Y] [AddCommGroup Z] [Module F Z] [TopologicalSpace Z]
    [NeBot (𝓝[≠] (0 : F × Z))] [Nontrivial Z] [LocallyCompactSpace Z]
    [T2Space Z] [TotallyDisconnectedSpace Z] [ContinuousNeg Z]
    {φ : F → kˣ} {c : C → F}

theorem first_models {A L Q W : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Group L] [TopologicalSpace L] [AddCommGroup W] [Module k W]
    (d : CharacterData φ) (n : ℕ) (nk : (n:k) ≠ 0)
    (lim : Tendsto (fun m : ℕ => (n:F)^m) atTop (𝓝 0))
    (sm : ∀ v, IsLocallyConstant (fun g => ρ (D.incl g) v))
    (fixed : ∀ v, (∀ g, ρ (D.incl g) v = v) → v = 0)
    (rank : ∀ v X, X.IsSymm → freq d.add (ρ.comp D.incl) X v → X.rank ≤ 1)
    (nz : ∀ j, c j ≠ 0) (reps : ∀ b : F, b ≠ 0 → ∃ j s, s ≠ 0 ∧ b = c j * s^2)
    (U : ∀ j, SliceModel φ 0 1 (c j) A L Q W) (origin : ∀ j, (U j).AtOrigin)
    (B : PlaneModels φ c π Y Z) (first : ∀ g, D.incl (π g) = τ (i g)) :
    ContainsUnary (ρ.comp D.incl) (ρ.comp τ) i B.Ω := by
  have small := of_rank_bound d (ρ.comp D.incl) n nk lim sm rank
  obtain ⟨coords⟩ := small.coordinates fixed nz reps B.ω B.M
    (fun j => (U j).stab small (nz j) (origin j))
  let R := fun j => (B.M j).model d (nz j) (B.cp j) B.e B.ec B.ei
  exact from_local_constituents (ρ.comp D.incl) (ρ.comp τ) i π
    (fun g => congrArg ρ (first g)) B.Ω (fun j => (R j).coreAction)
    (fun j => B.slice d j (nz j)) (coords.copies R)

end
end ACSP.Sp.Line
