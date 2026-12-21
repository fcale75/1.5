import ACSP.Nonconstant

/-!
# One vector for the split places

The first auxiliary prime gives a choice of one place and one
nonzero stable submodule. Every second place gives a bound on that
very module. Choose a single vector whose restriction is nonconstant
and has finite range in the space of characters of the perpendicular.
-/
namespace ACSP.Sp.Line
open Matrix Filter Topology OddDivision Detection ClassSet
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
    {J : Type} [Nonempty J] {P : J → Type} [∀ r, Field (P r)]
    [∀ r, TopologicalSpace (P r)] [∀ r, IsTopologicalRing (P r)] [∀ r, T2Space (P r)]
    [∀ r, NeZero (2 : P r)] {ψ : ∀ r, P r → kˣ}

set_option maxHeartbeats 280000 in
theorem common (d : CharacterData φ) (p : ℕ) (pf : (p:F) ≠ 0) (pk : (p:k) ≠ 0)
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
    (ι : ∀ r, SL (P r) →* GroupSp (Fin 3) (P r)) (action : ∀ r, ActsOnPair 2 (ι r))
    (j : ∀ r, SL (P r) →* T) (second : ∀ r g, (E r).incl (ι r g) = τ (j r g))
    (near : ∀ l r, Near (D l) (E r) ρ res)
    (e : ∀ r, CharacterData (ψ r)) (t : J → ℕ) (tk : ∀ r, (t r:k) ≠ 0)
    (lt : ∀ r, Tendsto (fun m : ℕ => (t r:P r)^m) atTop (𝓝 0))
    (tests : ∀ l r, SplitTests Δ (i l) (j r) (ψ r) (models l).Ω)
    {v : V} (nv : v ≠ 0) :
    ∃ l : I, ∃ M : Submodule k V, ∃ stable : ∀ g x, x ∈ M → ρ g x ∈ M, ∃ x : M,
      let μ := Shear.restrict ρ M stable
      let f := restriction (ρ.comp τ) res x.val
      f (i l (n 1)) ≠ f 1 ∧ (Set.range f).Finite ∧
      (∀ y X, X.IsSymm → freq d.add (μ.comp (D l).incl) X y → X.rank ≤ 1) ∧
      ∀ r y X, X.IsSymm → freq (e r).add (μ.comp (E r).incl) X y → X.rank ≤ 1 := by
  let _ := d.compact
  have smooth (l) (x : V) := (sm x).comp_continuous (ct l)
  obtain ⟨l,M,nzM,stable,rank⟩ := B.choose ρ d.add p pf pk lim (integral_compact d.O)
    (integral_units d.O p lim) d.lc (fun l x => by rw [← incl]; exact smooth l x)
    exclude v nv
  rw [← incl] at rank
  let μ := Shear.restrict ρ M stable
  have fix := fixed_restriction stable (D l).incl (fixed l)
  have copies := first_models d p pk lim (ρ := μ) (D := D l)
    (smooth_restriction stable _ (smooth l)) fix rank nz reps U origin (models l) (first l)
  obtain ⟨r⟩ := (inferInstance : Nonempty J)
  have det : DetectTwo (μ.comp τ) (i l) (μ.comp (E r).incl) (res.comp M.subtype) :=
    detect_two (D := D l) (E := E r) (π := π l) (τ := τ) (i := i l) stable sm (cd l) (ce r) (de l r) (ed l r) (first l) (near l r)
  obtain ⟨w,hw,nw⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nzM
  obtain ⟨x,hx⟩ := nonconstant (ρ := μ.comp (D l).incl)
    (σ := μ.comp (E r).incl) (τ := μ.comp τ) (i := i l) (res := res.comp M.subtype) (axis l)
    (fun g => congrArg μ (first l g)) det fix (v := ⟨w,hw⟩) (fun h => nw (congrArg Subtype.val h))
  refine ⟨l,M,stable,x,hx,finite_values (τ := ρ.comp τ) cp
    (fun z => (sm z).comp_continuous cont) rat x.val,rank,?_⟩
  intro r'
  exact propagate (D := D l) (E := E r') (π := π l) (ι := ι r') (τ := τ) (i := i l)
    (j := j r') (Ω := (models l).Ω) (res := res) stable sm (cd l) (ce r') (de l r') (ed l r') (first l) (near l r')
    (second r') (action r') cont (ei r') rat (e r') (t r') (tk r') (lt r') copies (tests l r')

end
end ACSP.Sp.Line
