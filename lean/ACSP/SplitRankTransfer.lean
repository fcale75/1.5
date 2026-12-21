import ACSP.SplitDetection

/-!
# Rank at a second split place

The arithmetic input excludes a nontrivial value on one coset
and the trivial value on its kernel. The rank argument requires
only the two indicated sets of matrices, with no assumption on
the characters of the ambient representation.
-/
namespace ACSP.Sp.Line
open Matrix Filter Topology Shear OddDivision
noncomputable section
variable {G T S I X Y H k : Type} [Group G] [Group T] [Group S]
    [TopologicalSpace T] [Field k] [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    [AddCommGroup H] [Module k H]
    {ρ : G →* X ≃ₗ[k] X} {τ : T →* X ≃ₗ[k] X} {res : X →ₗ[k] H}
    {Δ : Subgroup T} {i : S →* T} {Ω : I → S →* Y ≃ₗ[k] Y}
    {P : Type} [Field P] {ψ : P → kˣ} {σ : GroupSp (Fin 3) P →* X ≃ₗ[k] X}
    {j : SL P →* T} {ι : SL P →* GroupSp (Fin 3) P}

def Value (ψ : P → kˣ) (K : Set (Binary P)) (q s : P) (A : Binary P) (g : SL P) (b : k) : Prop :=
  ∃ M ∈ K, g.val = 1 + q • M ∧ (ψ (s * trace (A * M)) : k) = b

def traceSpace (ι : SL P →* GroupSp (Fin 3) P) (σ : GroupSp (Fin 3) P →* X ≃ₗ[k] X)
    (ψ : P → kˣ) (K : Set (Binary P)) (q s : P) (A : Binary P) : Submodule k X where
  carrier := {x | HasTrace ι σ ψ K q s A x}
  zero_mem' := by intro _ _ _ _; simp
  add_mem' := by
    intro x y hx hy M hM g hg
    rw [map_add,hx M hM g hg,hy M hM g hg,smul_add]
  smul_mem' := by
    intro c x hx M hM g hg
    rw [map_smul,hx M hM g hg,smul_comm]

theorem trace_zero (models : ContainsUnary ρ τ i Ω) (detect : DetectTwo τ i σ res)
    (smooth : ∀ x, IsLocallyConstant (fun t => τ t x))
    (rational : ∀ δ ∈ Δ, ∀ x, res (τ δ x) = res x)
    (comm : ∀ g h, Commute (ρ g) (σ h)) (agree : ∀ g, σ (ι g) = τ (j g))
    {K : Set (Binary P)} {q s : P} {A : Binary P}
    {N : Type} {m : N → SL P} {u : SL P} {a : k}
    (ker : ∀ z, Value ψ K q s A (m z) 1) (other : Value ψ K q s A u a)
    (unary : ∀ c, UnaryExclusion Δ i (j ∘ m) (j u) a (Ω c))
    {x : X} (h : HasTrace ι σ ψ K q s A x) : x = 0 := by
  let W := traceSpace ι σ ψ K q s A
  have stable (g : G) (y : X) (hy : y ∈ W) : ρ g y ∈ W := by
    intro M hM l hl
    rw [← LinearEquiv.mul_apply,← (comm g (ι l)).eq,LinearEquiv.mul_apply,hy M hM l hl,map_smul]
  have test (y : X) (hy : y ∈ W) (B : X →ₗ[k] X) (cb : ∀ g y, B (σ g y) = σ g (B y))
      {g b} (v : Value ψ K q s A g b) : τ (j g) (B y) = b • B y := by
    obtain ⟨M,hM,hg,rfl⟩ := v
    rw [← agree,← cb,hy M hM g hg,map_smul]
  have bot := exclude_joint models detect smooth rational unary W stable
    (fun y hy B cb z => (test y hy B cb (ker z)).trans (one_smul k _))
    (fun y hy B cb => test y hy B cb other)
  have hx : x ∈ W := h
  rwa [bot,Submodule.mem_bot] at hx

variable [TopologicalSpace P] [IsTopologicalRing P] [NeZero (2:P)] [T2Space P]

def SplitTests (Δ : Subgroup T) (i : S →* T) (j : SL P →* T) (ψ : P → kˣ)
    (Ω : I → S →* Y ≃ₗ[k] Y) : Prop :=
  ∀ a b : P, a ≠ 0 → b ≠ 0 → ∃ (s : P) (r : ℕ → Pˣ) (K : Set (Binary P)),
    s ≠ 0 ∧ Tendsto (fun n => (r n).val) atTop (𝓝 0) ∧ IsCompact K ∧
    ∀ᶠ n in atTop, ∃ (N : Type) (m : N → SL P) (u : SL P) (val : k), val ≠ 1 ∧
      (∀ z, Value ψ K (s * (r n).val^2) s (dual a b) (m z) 1) ∧
      Value ψ K (s * (r n).val^2) s (dual a b) u val ∧
      ∀ c, UnaryExclusion Δ i (j ∘ m) (j u) val (Ω c)

theorem second_rank (models : ContainsUnary ρ τ i Ω) (detect : DetectTwo τ i σ res)
    (smooth : ∀ x, IsLocallyConstant (fun t => τ t x))
    (rational : ∀ δ ∈ Δ, ∀ x, res (τ δ x) = res x)
    (comm : ∀ g h, Commute (ρ g) (σ h)) (agree : ∀ g, σ (ι g) = τ (j g))
    (axis : ActsOnPair 2 ι) (sm : ∀ x, IsLocallyConstant (fun g => σ g x))
    (add : ∀ x y, ψ (x+y) = ψ x * ψ y) (lc : IsLocallyConstant ψ)
    (t : ℕ) (tk : (t : k) ≠ 0) (lt : Tendsto (fun m : ℕ => (t : P)^m) atTop (𝓝 0))
    (tests : SplitTests Δ i j ψ Ω) :
    ∀ x M, M.IsSymm → freq add σ M x → M.rank ≤ 1 := by
  intro x M sym occ
  by_contra! high
  obtain ⟨a,b,ha,hb,hit⟩ := high_rank_trace add σ sm axis lc t tk lt sym high occ
  obtain ⟨s,r,K,ns,lim,cp,good⟩ := tests a b ha hb
  obtain ⟨_,⟨_,nz,trace⟩,_,_,_,_,_,ker,other,unary⟩ :=
    ((hit s ns r lim K cp).and good).exists
  exact nz (trace_zero models detect smooth rational comm agree ker other unary trace)

end
end ACSP.Sp.Line
